// Package limbmodel turns the straight-line limb arithmetic of the root
// package into Lean definitions.
//
// It reads the Go source, runs a function symbolically with one unknown per
// input word, and records every 64-bit operation the function performs. Loops
// have constant bounds, so they unroll. A call to another extracted function
// stays a call, and a call to any other function of the package is followed.
// The result is a list of operations in the order the code executes them,
// which prints as a chain of let bindings over the natural numbers.
//
// The executor understands only the constructs the limb code uses and panics
// on the others it meets. It is not a verified reading of Go: the tests of the
// root package compare each extracted function with the compiled one. It does
// not model aliasing: an extracted function is run with every pointer argument
// in its own storage, and a carry or borrow input is assumed to be 0 or 1, as
// math/bits requires.
package limbmodel

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// Node is one word-valued expression: an input, a constant, or an operation
// on earlier nodes.
type Node struct {
	// Op is "in", "const", "call", "proj", or the name of a Lean
	// primitive.
	Op string

	// Args are the operands of an operation. A "proj" node has the call
	// it selects from as its only operand.
	Args []*Node

	// Name is the name of an input.
	Name string

	// Val is the value of a constant, or the index of the output that a
	// "proj" node selects.
	Val uint64

	// Callee is the function that a "call" node applies.
	Callee *Func

	id int
}

// conc is a value known while the executor runs: a constant, a loop counter
// or an array index.
type conc uint64

// array is the storage of a Go array of words.
type array struct {
	elems []any
	dirty bool
}

// strct is the storage of a FieldVal or a Scalar.
type strct struct {
	typ string
	n   *array
}

// binding is one variable. The flag ptr marks a pointer variable, for which
// assignment shares storage instead of copying it.
type binding struct {
	v   any
	ptr bool
}

// Model holds the parsed source and the functions extracted from it.
type Model struct {
	funcs   map[string]*ast.FuncDecl
	globals map[string]ast.Expr
	scopes  []map[string]*binding
	nextID  int

	// units maps the Go functions that are extracted on their own to the
	// names of their Lean definitions.
	units map[string]string

	// done holds the extracted functions, and order lists them with every
	// function after the ones it calls.
	done  map[string]*Func
	order []*Func
}

// Func is one extracted function.
type Func struct {
	// Name is the name of the Lean definition.
	Name string

	// Source names the Go function the definition was extracted from.
	Source string

	// Inputs are the input words in argument order.
	Inputs []*Node

	// Outputs are the result words in order.
	Outputs []*Node

	// ins and outs list the parameters, counting a receiver as the first,
	// whose words are inputs and whose arrays are written.
	ins, outs []int

	// results describes each Go result: the index of the parameter it
	// points to, or -1 for a word, which is then the next output.
	results []int
}

// Load parses the given Go source files.
func Load(paths ...string) (*Model, error) {
	m := &Model{
		funcs:   make(map[string]*ast.FuncDecl),
		globals: make(map[string]ast.Expr),
		units:   make(map[string]string),
		done:    make(map[string]*Func),
	}

	fset := token.NewFileSet()
	for _, path := range paths {
		f, err := parser.ParseFile(fset, path, nil, 0)
		if err != nil {
			return nil, err
		}

		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				m.funcs[funcKey(d)] = d

			case *ast.GenDecl:
				if d.Tok != token.CONST && d.Tok != token.VAR {
					continue
				}
				for _, s := range d.Specs {
					vs := s.(*ast.ValueSpec)
					for i, name := range vs.Names {
						if i < len(vs.Values) {
							m.globals[name.Name] = vs.Values[i]
						}
					}
				}
			}
		}
	}

	return m, nil
}

// funcKey names a function as "name" or a method as "Type.name".
func funcKey(d *ast.FuncDecl) string {
	if d.Recv == nil {
		return d.Name.Name
	}

	return typeName(d.Recv.List[0].Type) + "." + d.Name.Name
}

// typeName returns the name of a struct type or of a pointer to one.
func typeName(e ast.Expr) string {
	if s, ok := e.(*ast.StarExpr); ok {
		e = s.X
	}

	return e.(*ast.Ident).Name
}

func (m *Model) node(op string, args ...*Node) *Node {
	m.nextID++

	return &Node{Op: op, Args: args, id: m.nextID}
}

// word converts a value to a node. A known value becomes a constant.
func (m *Model) word(v any) *Node {
	switch v := v.(type) {
	case *Node:
		return v

	case conc:
		n := m.node("const")
		n.Val = uint64(v)

		return n
	}

	panic(fmt.Sprintf("limbmodel: %T is not a word", v))
}

// newValue builds the zero value, or a fresh symbolic value named after the
// variable when input is set, for a declared type. It reports whether the type
// is a pointer.
func (m *Model) newValue(t ast.Expr, name string, input bool) (any, bool) {
	if s, ok := t.(*ast.StarExpr); ok {
		v, _ := m.newValue(s.X, name, input)
		return v, true
	}

	switch t := t.(type) {
	case *ast.Ident:
		if t.Name == "uint64" {
			if !input {
				return conc(0), false
			}
			n := m.node("in")
			n.Name = name

			return n, false
		}

		// FieldVal and Scalar both wrap six limbs in a field called n.
		if t.Name != "FieldVal" && t.Name != "Scalar" {
			panic("limbmodel: unsupported type " + t.Name)
		}
		elem := &ast.Ident{Name: "uint64"}
		arr := &ast.ArrayType{
			Len: &ast.BasicLit{Kind: token.INT, Value: "6"},
			Elt: elem,
		}
		n, _ := m.newValue(arr, name, input)

		return &strct{typ: t.Name, n: n.(*array)}, false

	case *ast.ArrayType:
		size := int(m.eval(t.Len).(conc))
		a := &array{elems: make([]any, size)}
		for i := range a.elems {
			a.elems[i], _ = m.newValue(
				t.Elt, name+strconv.Itoa(i), input,
			)
		}

		return a, false
	}

	panic(fmt.Sprintf("limbmodel: unsupported type %T", t))
}

// clone copies the storage of an array or a struct. Words are immutable and
// are returned as they are.
func clone(v any) any {
	switch v := v.(type) {
	case *array:
		return &array{elems: append([]any(nil), v.elems...)}

	case *strct:
		return &strct{typ: v.typ, n: clone(v.n).(*array)}
	}

	return v
}

// store copies src into the storage dst.
func store(dst, src any) {
	switch d := dst.(type) {
	case *array:
		copy(d.elems, src.(*array).elems)
		d.dirty = true

	case *strct:
		store(d.n, src.(*strct).n)

	default:
		panic(fmt.Sprintf("limbmodel: cannot store into %T", dst))
	}
}

func (m *Model) push() {
	m.scopes = append(m.scopes, make(map[string]*binding))
}

func (m *Model) pop() {
	m.scopes = m.scopes[:len(m.scopes)-1]
}

func (m *Model) define(name string, v any, ptr bool) {
	if name == "_" {
		return
	}
	m.scopes[len(m.scopes)-1][name] = &binding{v: v, ptr: ptr}
}

// lookup finds a variable in the scopes of the current call. Package-level
// constants and arrays are evaluated on first use.
func (m *Model) lookup(name string) *binding {
	for i := len(m.scopes) - 1; i >= 0; i-- {
		if m.scopes[i] == nil {
			// A nil scope marks the start of the current call.
			break
		}
		if b, ok := m.scopes[i][name]; ok {
			return b
		}
	}

	e, ok := m.globals[name]
	if !ok {
		panic("limbmodel: undefined " + name)
	}

	return &binding{v: m.eval(e)}
}

// isPtr reports whether an expression denotes a pointer, in which case a
// definition from it shares storage.
func (m *Model) isPtr(e ast.Expr) bool {
	switch e := e.(type) {
	case *ast.UnaryExpr:
		return e.Op == token.AND

	case *ast.Ident:
		return m.lookup(e.Name).ptr

	case *ast.CallExpr:
		// The only calls that return storage are methods that return
		// their receiver.
		return true
	}

	return false
}

// eval evaluates an expression with a single value.
func (m *Model) eval(e ast.Expr) any {
	switch e := e.(type) {
	case *ast.BasicLit:
		v, err := strconv.ParseUint(e.Value, 0, 64)
		if err != nil {
			panic(err)
		}

		return conc(v)

	case *ast.Ident:
		return m.lookup(e.Name).v

	case *ast.ParenExpr:
		return m.eval(e.X)

	case *ast.StarExpr:
		return m.eval(e.X)

	case *ast.SelectorExpr:
		if e.Sel.Name != "n" {
			panic("limbmodel: unsupported field " + e.Sel.Name)
		}

		return m.eval(e.X).(*strct).n

	case *ast.IndexExpr:
		a := m.eval(e.X).(*array)
		return a.elems[m.eval(e.Index).(conc)]

	case *ast.CompositeLit:
		a, _ := m.newValue(e.Type, "", false)
		for i, elt := range e.Elts {
			a.(*array).elems[i] = m.eval(elt)
		}

		return a

	case *ast.UnaryExpr:
		x := m.eval(e.X)
		switch e.Op {
		case token.AND:
			return x

		case token.SUB:
			return m.node("wneg", m.word(x))
		}

	case *ast.BinaryExpr:
		return m.binary(e.Op, m.eval(e.X), m.eval(e.Y))

	case *ast.CallExpr:
		res := m.call(e)
		if len(res) != 1 {
			panic("limbmodel: call used as a single value")
		}

		return res[0]
	}

	panic(fmt.Sprintf("limbmodel: unsupported expression %T", e))
}

// binary applies a binary operator. Two known operands fold, which is how
// array indices are computed. Anything else becomes a node.
func (m *Model) binary(op token.Token, x, y any) any {
	cx, okx := x.(conc)
	cy, oky := y.(conc)
	if okx && oky {
		switch op {
		case token.ADD:
			return cx + cy
		case token.SUB:
			return cx - cy
		case token.MUL:
			return cx * cy
		}
		panic("limbmodel: unsupported constant operator " + op.String())
	}

	names := map[token.Token]string{
		token.ADD: "wadd", token.SUB: "wsub", token.MUL: "wmul",
		token.OR: "lor", token.AND: "land", token.XOR: "lxor",
		token.SHL: "shl", token.SHR: "shr",
	}
	name, ok := names[op]
	if !ok {
		panic("limbmodel: unsupported operator " + op.String())
	}
	if (op == token.SHL || op == token.SHR) && !oky {
		panic("limbmodel: shift by an unknown amount")
	}

	return m.node(name, m.word(x), m.word(y))
}

// call evaluates a call and returns its results.
func (m *Model) call(e *ast.CallExpr) []any {
	switch fn := e.Fun.(type) {
	case *ast.Ident:
		if fn.Name == "copy" {
			dst := e.Args[0].(*ast.SliceExpr)
			src := e.Args[1].(*ast.SliceExpr)
			if dst.Low != nil || src.Low != nil {
				panic("limbmodel: unsupported copy")
			}
			d := m.eval(dst.X).(*array)
			s := m.eval(src.X).(*array)

			// As in Go, copy moves as many words as the shorter
			// of the two slices holds.
			high := func(e ast.Expr, a *array) int {
				if e == nil {
					return len(a.elems)
				}

				return int(m.eval(e).(conc))
			}
			k := min(high(dst.High, d), high(src.High, s))
			copy(d.elems[:k], s.elems[:k])
			d.dirty = true

			return nil
		}

		return m.invoke(fn.Name, nil, e.Args)

	case *ast.SelectorExpr:
		if pkg, ok := fn.X.(*ast.Ident); ok && pkg.Name == "bits" {
			var args []*Node
			for _, a := range e.Args {
				args = append(args, m.word(m.eval(a)))
			}

			switch fn.Sel.Name {
			case "Mul64":
				return []any{
					m.node("mulHi", args...),
					m.node("mulLo", args...),
				}

			case "Add64":
				return []any{
					m.node("addLo", args...),
					m.node("addCy", args...),
				}

			case "Sub64":
				return []any{
					m.node("subLo", args...),
					m.node("subBw", args...),
				}
			}
			panic("limbmodel: unsupported bits." + fn.Sel.Name)
		}

		recv := m.eval(fn.X).(*strct)

		return m.invoke(recv.typ+"."+fn.Sel.Name, recv, e.Args)
	}

	panic(fmt.Sprintf("limbmodel: unsupported call %T", e.Fun))
}

// invoke runs a function of the package on evaluated arguments.
func (m *Model) invoke(key string, recv *strct, args []ast.Expr) []any {
	d, ok := m.funcs[key]
	if !ok {
		panic("limbmodel: unknown function " + key)
	}

	// Arguments are evaluated in the caller's scope.
	var vals []any
	for _, a := range args {
		vals = append(vals, m.eval(a))
	}

	if _, ok := m.units[key]; ok {
		return m.apply(m.Extract(key), recv, vals)
	}

	return m.run(d, recv, vals)
}

// words returns the storage behind a parameter value, or nil for a word.
func words(v any) *array {
	switch v := v.(type) {
	case *array:
		return v
	case *strct:
		return v.n
	}

	return nil
}

// apply records a call to an extracted function instead of following it.
func (m *Model) apply(f *Func, recv *strct, vals []any) []any {
	if recv != nil {
		vals = append([]any{recv}, vals...)
	}

	// The extracted function was run with every argument in its own
	// storage, so a call that writes through one argument and passes the
	// same storage as another is not the function that was extracted.
	for _, o := range f.outs {
		for i := range vals {
			if i != o && words(vals[i]) == words(vals[o]) {
				panic("limbmodel: aliased arguments to " + f.Name)
			}
		}
	}

	// The operands come first, so that every node is created after the
	// nodes it uses.
	var args []*Node
	for _, i := range f.ins {
		if a := words(vals[i]); a != nil {
			for _, e := range a.elems {
				args = append(args, m.word(e))
			}
		} else {
			args = append(args, m.word(vals[i]))
		}
	}
	call := m.node("call", args...)
	call.Callee = f

	k := 0
	next := func() *Node {
		n := m.node("proj", call)
		n.Val = uint64(k)
		k++

		return n
	}
	for _, i := range f.outs {
		a := words(vals[i])
		for j := range a.elems {
			a.elems[j] = next()
		}
		a.dirty = true
	}

	var res []any
	for _, r := range f.results {
		if r >= 0 {
			res = append(res, vals[r])
		} else {
			res = append(res, next())
		}
	}

	return res
}

// run executes a function body in a fresh scope.
func (m *Model) run(d *ast.FuncDecl, recv *strct, vals []any) []any {
	m.scopes = append(m.scopes, nil)
	m.push()
	defer func() {
		m.pop()
		m.pop()
	}()

	if d.Recv != nil {
		m.define(d.Recv.List[0].Names[0].Name, recv, true)
	}

	i := 0
	for _, field := range d.Type.Params.List {
		_, ptr := field.Type.(*ast.StarExpr)
		for _, name := range field.Names {
			m.define(name.Name, vals[i], ptr)
			i++
		}
	}

	// Named results are ordinary variables that start at zero.
	if d.Type.Results != nil {
		for _, field := range d.Type.Results.List {
			for _, name := range field.Names {
				v, ptr := m.newValue(field.Type, "", false)
				m.define(name.Name, v, ptr)
			}
		}
	}

	res, done := m.block(d.Body.List)
	if !done && d.Type.Results != nil {
		panic("limbmodel: function ends without a return")
	}

	return res
}

// block executes statements and reports whether one of them returned.
func (m *Model) block(stmts []ast.Stmt) ([]any, bool) {
	for _, s := range stmts {
		if res, done := m.stmt(s); done {
			return res, true
		}
	}

	return nil, false
}

func (m *Model) stmt(s ast.Stmt) ([]any, bool) {
	switch s := s.(type) {
	case *ast.DeclStmt:
		for _, spec := range s.Decl.(*ast.GenDecl).Specs {
			vs := spec.(*ast.ValueSpec)
			if len(vs.Values) != 0 {
				panic("limbmodel: unsupported var with a value")
			}
			for _, name := range vs.Names {
				v, ptr := m.newValue(vs.Type, "", false)
				m.define(name.Name, v, ptr)
			}
		}

	case *ast.AssignStmt:
		m.assign(s)

	case *ast.IncDecStmt:
		if s.Tok != token.INC {
			panic("limbmodel: unsupported statement " + s.Tok.String())
		}
		b := m.lookup(s.X.(*ast.Ident).Name)
		b.v = b.v.(conc) + 1

	case *ast.ExprStmt:
		m.call(s.X.(*ast.CallExpr))

	case *ast.BlockStmt:
		m.push()
		defer m.pop()

		return m.block(s.List)

	case *ast.ReturnStmt:
		var res []any
		for _, r := range s.Results {
			res = append(res, m.eval(r))
		}

		return res, true

	case *ast.ForStmt:
		m.push()
		defer m.pop()

		m.stmt(s.Init)
		for {
			cond := s.Cond.(*ast.BinaryExpr)
			if cond.Op != token.LSS {
				panic("limbmodel: unsupported loop condition")
			}
			if m.eval(cond.X).(conc) >= m.eval(cond.Y).(conc) {
				break
			}
			if _, done := m.stmt(s.Body); done {
				panic("limbmodel: return inside a loop")
			}
			m.stmt(s.Post)
		}

	case *ast.RangeStmt:
		if s.Value != nil {
			panic("limbmodel: unsupported range with a value")
		}
		size := len(m.eval(s.X).(*array).elems)
		for i := 0; i < size; i++ {
			m.push()
			m.define(s.Key.(*ast.Ident).Name, conc(i), false)
			_, done := m.stmt(s.Body)
			m.pop()
			if done {
				panic("limbmodel: return inside a loop")
			}
		}

	default:
		panic(fmt.Sprintf("limbmodel: unsupported statement %T", s))
	}

	return nil, false
}

// assign executes an assignment or a definition.
func (m *Model) assign(s *ast.AssignStmt) {
	// Compound assignment: x op= y.
	ops := map[token.Token]token.Token{
		token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB,
		token.XOR_ASSIGN: token.XOR, token.SHL_ASSIGN: token.SHL,
	}
	if op, ok := ops[s.Tok]; ok {
		v := m.binary(op, m.eval(s.Lhs[0]), m.eval(s.Rhs[0]))
		m.set(s.Lhs[0], v, false, false)

		return
	}
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		panic("limbmodel: unsupported assignment " + s.Tok.String())
	}

	// Every right-hand side is evaluated before anything is stored.
	var (
		vals []any
		ptrs []bool
	)
	if len(s.Rhs) == 1 && len(s.Lhs) > 1 {
		vals = m.call(s.Rhs[0].(*ast.CallExpr))
		ptrs = make([]bool, len(vals))
	} else {
		for _, r := range s.Rhs {
			v := m.eval(r)
			ptr := m.isPtr(r)
			if !ptr {
				// A value assignment must not see later writes
				// to its source.
				v = clone(v)
			}
			vals = append(vals, v)
			ptrs = append(ptrs, ptr)
		}
	}
	if len(vals) != len(s.Lhs) {
		panic("limbmodel: assignment count mismatch")
	}

	for i, l := range s.Lhs {
		m.set(l, vals[i], ptrs[i], s.Tok == token.DEFINE)
	}
}

// set stores v in the place that l denotes.
func (m *Model) set(l ast.Expr, v any, ptr, define bool) {
	switch l := l.(type) {
	case *ast.Ident:
		if l.Name == "_" {
			return
		}

		// A definition reuses a variable of the innermost scope and
		// declares one otherwise.
		b, ok := m.scopes[len(m.scopes)-1][l.Name]
		if define && !ok {
			m.define(l.Name, v, ptr)
			return
		}
		if !ok {
			b = m.lookup(l.Name)
		}

		switch v.(type) {
		case *Node, conc:
			b.v = v
		default:
			if b.ptr {
				panic("limbmodel: assignment to a pointer variable")
			}
			store(b.v, v)
		}

	case *ast.IndexExpr:
		a := m.eval(l.X).(*array)
		a.elems[m.eval(l.Index).(conc)] = v
		a.dirty = true

	case *ast.StarExpr:
		store(m.eval(l.X), v)

	case *ast.SelectorExpr:
		store(m.eval(l), v)

	default:
		panic(fmt.Sprintf("limbmodel: unsupported assignment to %T", l))
	}
}

// Unit marks the Go function key, "name" or "Type.name", for extraction as
// the Lean definition lean. A call to it from another extracted function is
// recorded as a call to that definition.
func (m *Model) Unit(lean, key string) {
	m.units[key] = lean
}

// Extract runs the named unit on symbolic inputs and returns it as a Func.
//
// The inputs are the words of every parameter the result depends on, in
// parameter order with the receiver first. The outputs are the words of every
// array the function wrote through a pointer, in the same order, followed by
// the word results.
func (m *Model) Extract(key string) *Func {
	if f, ok := m.done[key]; ok {
		return f
	}

	d, ok := m.funcs[key]
	if !ok {
		panic("limbmodel: unknown function " + key)
	}

	// A unit starts from its own scopes. Building the symbolic parameters
	// evaluates array lengths, which needs a scope to look names up in.
	saved := m.scopes
	m.scopes = nil
	m.push()
	defer func() { m.scopes = saved }()

	type param struct {
		v      any
		inputs []*Node
	}
	var params []param
	add := func(t ast.Expr, name string) any {
		v, _ := m.newValue(t, name, true)

		p := param{v: v}
		if a := words(v); a != nil {
			for _, e := range a.elems {
				p.inputs = append(p.inputs, e.(*Node))
			}
		} else {
			p.inputs = []*Node{v.(*Node)}
		}
		params = append(params, p)

		return v
	}

	var recv *strct
	if d.Recv != nil {
		f := d.Recv.List[0]
		recv = add(f.Type, f.Names[0].Name).(*strct)
	}
	var vals []any
	for _, field := range d.Type.Params.List {
		for _, name := range field.Names {
			vals = append(vals, add(field.Type, name.Name))
		}
	}

	res := m.run(d, recv, vals)

	f := &Func{Name: m.units[key], Source: key}
	for i, p := range params {
		a := words(p.v)
		if a == nil || !a.dirty {
			continue
		}
		f.outs = append(f.outs, i)
		for _, e := range a.elems {
			f.Outputs = append(f.Outputs, m.word(e))
		}
	}
	for _, r := range res {
		if words(r) == nil {
			f.results = append(f.results, -1)
			f.Outputs = append(f.Outputs, m.word(r))

			continue
		}

		// A pointer result is one of the parameters.
		found := -1
		for i, p := range params {
			if p.v == r {
				found = i
			}
		}
		if found < 0 {
			panic("limbmodel: result is not a parameter")
		}
		f.results = append(f.results, found)
	}

	// Keep the parameters that the outputs can reach.
	used := make(map[*Node]bool)
	for _, n := range f.nodes() {
		used[n] = true
	}
	for i, p := range params {
		keep := false
		for _, in := range p.inputs {
			keep = keep || used[in]
		}
		if keep {
			f.ins = append(f.ins, i)
			f.Inputs = append(f.Inputs, p.inputs...)
		}
	}

	m.done[key] = f
	m.order = append(m.order, f)

	return f
}

// nodes returns every node the outputs depend on, in the order the code
// created them.
func (f *Func) nodes() []*Node {
	seen := make(map[*Node]bool)
	var all []*Node
	var visit func(n *Node)
	visit = func(n *Node) {
		if seen[n] {
			return
		}
		seen[n] = true
		for _, a := range n.Args {
			visit(a)
		}
		all = append(all, n)
	}
	for _, o := range f.Outputs {
		visit(o)
	}
	sort.Slice(all, func(i, j int) bool { return all[i].id < all[j].id })

	return all
}

// Lean prints the function as a Lean definition over the natural numbers.
func (f *Func) Lean() string {
	names := make(map[*Node]string)
	ref := func(n *Node) string {
		if n.Op == "const" {
			return strconv.FormatUint(n.Val, 10)
		}

		return names[n]
	}

	var b strings.Builder
	fmt.Fprintf(&b, "/-- Extracted from `%s`. -/\ndef %s", f.Source, f.Name)
	if len(f.Inputs) > 0 {
		b.WriteString(" (")
		for _, in := range f.Inputs {
			names[in] = in.Name
			b.WriteString(in.Name + " ")
		}
		b.WriteString(": ℕ)")
	}
	b.WriteString(" :\n    ")
	for i := range f.Outputs {
		if i > 0 {
			b.WriteString(" × ")
		}
		b.WriteString("ℕ")
	}
	b.WriteString(" :=\n")

	k := 0
	for _, n := range f.nodes() {
		if n.Op == "in" || n.Op == "const" {
			continue
		}
		if n.Op == "proj" {
			// Output i of a call is a projection of its tuple.
			outs := len(n.Args[0].Callee.Outputs)
			name := names[n.Args[0]]
			if outs > 1 {
				name += strings.Repeat(".2", int(n.Val))
				if int(n.Val) < outs-1 {
					name += ".1"
				}
			}
			names[n] = name

			continue
		}
		k++
		names[n] = "x" + strconv.Itoa(k)

		op := n.Op
		if op == "call" {
			op = n.Callee.Name
		}
		fmt.Fprintf(&b, "  let %s := %s", names[n], op)
		for _, a := range n.Args {
			b.WriteString(" " + ref(a))
		}
		b.WriteString("\n")
	}

	b.WriteString("  (")
	for i, o := range f.Outputs {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(ref(o))
	}
	b.WriteString(")\n")

	return b.String()
}

// Eval computes the outputs for concrete inputs. It follows the definitions
// of the Lean primitives over unbounded integers and never relies on Go's own
// 64-bit arithmetic, so a comparison with the compiled function tests the
// primitives and the extraction together.
func (f *Func) Eval(inputs []uint64) []uint64 {
	w := new(big.Int).Lsh(big.NewInt(1), 64)
	vals := make(map[*Node]*big.Int)
	for i, in := range f.Inputs {
		vals[in] = new(big.Int).SetUint64(inputs[i])
	}
	calls := make(map[*Node][]uint64)

	for _, n := range f.nodes() {
		var a [3]*big.Int
		if n.Op != "call" {
			for i, arg := range n.Args {
				a[i] = vals[arg]
			}
		}

		r := new(big.Int)
		switch n.Op {
		case "in":
			continue
		case "call":
			args := make([]uint64, len(n.Args))
			for i, arg := range n.Args {
				args[i] = vals[arg].Uint64()
			}
			calls[n] = n.Callee.Eval(args)

			continue
		case "proj":
			r.SetUint64(calls[n.Args[0]][n.Val])
		case "const":
			r.SetUint64(n.Val)
		case "mulHi":
			r.Mul(a[0], a[1]).Quo(r, w)
		case "mulLo":
			r.Mul(a[0], a[1]).Mod(r, w)
		case "addLo":
			r.Add(a[0], a[1]).Add(r, a[2]).Mod(r, w)
		case "addCy":
			r.Add(a[0], a[1]).Add(r, a[2]).Quo(r, w)
		case "subLo":
			r.Add(a[0], w).Sub(r, a[1]).Sub(r, a[2]).Mod(r, w)
		case "subBw":
			if a[0].Cmp(new(big.Int).Add(a[1], a[2])) < 0 {
				r.SetInt64(1)
			}
		case "wadd":
			r.Add(a[0], a[1]).Mod(r, w)
		case "wsub":
			r.Add(a[0], w).Sub(r, a[1]).Mod(r, w)
		case "wmul":
			r.Mul(a[0], a[1]).Mod(r, w)
		case "wneg":
			r.Sub(w, a[0]).Mod(r, w)
		case "shl":
			r.Lsh(a[0], uint(a[1].Uint64())).Mod(r, w)
		case "shr":
			r.Rsh(a[0], uint(a[1].Uint64()))
		case "lor":
			r.Or(a[0], a[1])
		case "land":
			r.And(a[0], a[1])
		case "lxor":
			r.Xor(a[0], a[1])
		default:
			panic("limbmodel: unknown primitive " + n.Op)
		}
		vals[n] = r
	}

	out := make([]uint64, len(f.Outputs))
	for i, o := range f.Outputs {
		if !vals[o].IsUint64() {
			panic("limbmodel: output exceeds a word")
		}
		out[i] = vals[o].Uint64()
	}

	return out
}

// Entry names one Go function to extract and the Lean definition it becomes.
type Entry struct {
	Lean, Go string
}

// Entries lists the functions of the root package that are extracted: the
// limb operations a caller uses and the helpers they are built from.
var Entries = []Entry{
	{"mul6", "mul6"},
	{"sqr6", "sqr6"},
	{"foldCarry", "foldCarry"},
	{"reduce", "reduce"},
	{"fieldMul", "FieldVal.Mul"},
	{"fieldSqr", "FieldVal.Square"},
	{"fieldAdd", "FieldVal.Add"},
	{"fieldSub", "FieldVal.Sub"},
	{"fieldNeg", "FieldVal.Negate"},
	{"fieldMulInt", "FieldVal.MulInt"},
	{"fieldNormalize", "FieldVal.Normalize"},
	{"addD", "addD"},
	{"scalarReduceOnce", "Scalar.reduceOnce"},
	{"scalarReduceWide", "Scalar.reduceWide"},
	{"scalarMul", "Scalar.Mul"},
	{"scalarSqr", "Scalar.Square"},
	{"scalarAdd", "Scalar.Add"},
	{"scalarNeg", "Scalar.Negate"},
	{"scalarSub", "Scalar.Sub"},
}

// ExtractAll extracts every entry from the root package in the directory dir.
// A function comes after the functions it calls.
func ExtractAll(dir string) ([]*Func, error) {
	m, err := Load(dir+"/field.go", dir+"/scalar.go")
	if err != nil {
		return nil, err
	}

	for _, e := range Entries {
		m.Unit(e.Lean, e.Go)
	}
	for _, e := range Entries {
		m.Extract(e.Go)
	}

	return m.order, nil
}

// leanHeader opens the generated Lean file.
const leanHeader = `import K384.Limbs.Prim

/-! The limb arithmetic of the Go implementation, one definition per Go
function. Each definition lists the 64-bit operations that the function
performs, in order, with loops unrolled. A call to another function in this
file stays a call, and the small helper mulAdd is expanded in place.

Generated from field.go and scalar.go by ` + "`go run ./cmd/k384 limbs`" + `. Do
not edit. -/
namespace K384.Limbs.Gen
open K384.Limbs

`

// LeanFile returns the generated Lean file for the given functions.
func LeanFile(fs []*Func) string {
	var b strings.Builder
	b.WriteString(leanHeader)
	for _, f := range fs {
		b.WriteString(f.Lean())
		b.WriteString("\n")
	}
	b.WriteString("end K384.Limbs.Gen\n")

	return b.String()
}
