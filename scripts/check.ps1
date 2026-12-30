# Run the normal Rust and Go validation suite from any working directory.
$ErrorActionPreference = 'Stop'
$Root = Split-Path -Parent $PSScriptRoot
Set-Location $Root

function Invoke-Checked {
    param(
        [Parameter(Mandatory = $true)][string]$Program,
        [Parameter(Mandatory = $true)][string[]]$Arguments
    )

    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "$Program $($Arguments -join ' ') failed with exit code $LASTEXITCODE"
    }
}

foreach ($Tool in @('cargo', 'go', 'python')) {
    if (-not (Get-Command $Tool -ErrorAction SilentlyContinue)) {
        throw "Required tool not found: $Tool"
    }
}

Write-Host "`n== Independent curve parameter cross-check =="
Invoke-Checked 'python' @('scripts/audit_parameters.py')

Write-Host "`n== Rust formatting =="
Invoke-Checked 'cargo' @('fmt', '--all', '--', '--check')

Write-Host "`n== Rust workspace tests =="
Invoke-Checked 'cargo' @('test', '--workspace')

Write-Host "`n== Rust Clippy =="
Invoke-Checked 'cargo' @('clippy', '--workspace', '--all-targets')

Write-Host "`n== Rust curve parameter verification =="
Invoke-Checked 'cargo' @('run', '--release', '-p', 'k384', '--', 'verify')

Write-Host "`n== Go reference tests =="
Push-Location (Join-Path $Root 'reference-go')
try {
    Invoke-Checked 'go' @('test', './...')
    Write-Host "`n== Go static vet =="
    Invoke-Checked 'go' @('vet', './...')
    Write-Host "`n== Cross-language vector reproducibility =="
    $VectorTemp = [System.IO.Path]::GetTempFileName()
    try {
        $Generated = & go run ./cmd/genvectors
        if ($LASTEXITCODE -ne 0) {
            throw "go run ./cmd/genvectors failed with exit code $LASTEXITCODE"
        }
        [System.IO.File]::WriteAllText($VectorTemp, (($Generated -join "`n") + "`n"))
        $Expected = Get-Content (Join-Path $Root 'tests/vectors/go_reference.txt') -Raw
        $Actual = Get-Content $VectorTemp -Raw
        if ($Actual -cne $Expected) {
            throw 'Generated Go vectors differ from tests/vectors/go_reference.txt'
        }
    }
    finally {
        Remove-Item $VectorTemp -Force -ErrorAction SilentlyContinue
    }
    Write-Host "`n== Go curve parameter verification =="
    Invoke-Checked 'go' @('run', './cmd/k384', 'verify')
}
finally {
    Pop-Location
}

if (Get-Command lake -CommandType Application -ErrorAction SilentlyContinue) {
    Write-Host "`n== Lean proof build and axiom report =="
    Push-Location (Join-Path $Root 'lean')
    try {
        Invoke-Checked 'lake' @('exe', 'cache', 'get', 'Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point', 'Mathlib.NumberTheory.LucasPrimality', 'Mathlib.Tactic.ReduceModChar', 'Mathlib.Tactic.NormNum.Prime', 'Mathlib.Tactic.LinearCombination', 'Mathlib.Tactic.Linarith', 'Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic', 'Mathlib.NumberTheory.LegendreSymbol.ZModChar', 'Mathlib.Tactic')
        Invoke-Checked 'lake' @('build')
        Invoke-Checked 'lake' @('env', 'lean', 'Audit.lean')
    }
    finally {
        Pop-Location
    }
}
else {
    Write-Host "`n== Lean proofs skipped (lake not installed; GitHub CI runs them) =="
}

if (Get-Command gp -CommandType Application -ErrorAction SilentlyContinue) {
    Write-Host "`n== PARI/GP mathematical cross-check =="
    Invoke-Checked 'gp' @('-fq', 'verify.gp')
}
else {
    Write-Host "`n== PARI/GP skipped (gp not installed) =="
}

Write-Host "`nAll available checks passed. Skipped optional checks are listed above."
