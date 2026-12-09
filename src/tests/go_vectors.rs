//! Replays vectors produced by the Go reference implementation. A mismatch
//! anywhere means the port and the reference disagree.

use super::*;
use crate::ecmult::{double_scalar_mult, scalar_base_mult, scalar_mult};
use crate::group::AffinePoint;
use crate::schnorr::{PrivateKey, PublicKey};

const VECTORS: &str = include_str!("../../tests/vectors/go_reference.txt");

fn point(x: &str, y: &str) -> AffinePoint {
    let p = AffinePoint::new(
        FieldVal::from_bytes(&hex_bytes(x)).unwrap(),
        FieldVal::from_bytes(&hex_bytes(y)).unwrap(),
    );
    p.expect("vector point is off the curve")
}

fn check(name: &str, got: &crate::JacobianPoint, x: &str, y: &str) {
    let a = got.to_affine();
    assert_eq!(to_hex(&a.x.to_bytes()), x, "{name}: x");
    assert_eq!(to_hex(&a.y.to_bytes()), y, "{name}: y");
}

#[test]
fn matches_go_reference() {
    let mut counts = std::collections::BTreeMap::<String, usize>::new();
    for line in VECTORS.lines() {
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split(' ').collect();
        *counts.entry(f[0].to_string()).or_default() += 1;
        match f[0] {
            "field_mul" => {
                let a = FieldVal::from_bytes(&hex_bytes(f[1])).unwrap();
                let b = FieldVal::from_bytes(&hex_bytes(f[2])).unwrap();
                assert_eq!(to_hex(&(a * b).to_bytes()), f[3]);
            }
            "field_inv" => {
                let a = FieldVal::from_bytes(&hex_bytes(f[1])).unwrap();
                assert_eq!(to_hex(&a.inverse().to_bytes()), f[2]);
                assert_eq!(to_hex(&a.inverse_var().to_bytes()), f[2]);
            }
            "field_sqrt" => {
                let a = FieldVal::from_bytes(&hex_bytes(f[1])).unwrap();
                let root = a.sqrt();
                assert_eq!(root.is_some(), f[2] == "true");
                // The root may differ in sign from Go's. Its square may not.
                assert_eq!(to_hex(&root.unwrap().square().to_bytes()), f[3]);
            }
            "scalar_mul" => {
                let a = Scalar::from_bytes(&hex_bytes(f[1])).unwrap();
                let b = Scalar::from_bytes(&hex_bytes(f[2])).unwrap();
                assert_eq!(to_hex(&(a * b).to_bytes()), f[3]);
            }
            "scalar_inv" => {
                let a = Scalar::from_bytes(&hex_bytes(f[1])).unwrap();
                assert_eq!(to_hex(&a.inverse().to_bytes()), f[2]);
                assert_eq!(to_hex(&a.inverse_var().to_bytes()), f[2]);
            }
            "base" => {
                let k = Scalar::from_bytes(&hex_bytes(f[1])).unwrap();
                check("base", &scalar_base_mult(&k), f[2], f[3]);
            }
            "mult" => {
                let k = Scalar::from_bytes(&hex_bytes(f[1])).unwrap();
                let p = point(f[2], f[3]);
                check("mult", &scalar_mult(&k, &p), f[4], f[5]);
            }
            "dmult" => {
                let a = Scalar::from_bytes(&hex_bytes(f[1])).unwrap();
                let p = point(f[2], f[3]);
                let b = Scalar::from_bytes(&hex_bytes(f[4])).unwrap();
                check(
                    "dmult",
                    &double_scalar_mult(Some(&a), &p, Some(&b)),
                    f[5],
                    f[6],
                );
            }
            "schnorr" => {
                let key = PrivateKey::from_bytes(&hex_bytes(f[1])).unwrap();
                let aux = (f[2] != "-").then(|| hex_bytes::<48>(f[2]));
                let msg: Vec<u8> = if f[3] == "-" {
                    Vec::new()
                } else {
                    (0..f[3].len() / 2)
                        .map(|i| u8::from_str_radix(&f[3][2 * i..2 * i + 2], 16).unwrap())
                        .collect()
                };
                assert_eq!(to_hex(&key.public_key().to_bytes()), f[4], "public key");
                let sig = key.sign(&msg, aux.as_ref()).unwrap();
                assert_eq!(to_hex(&sig), f[5], "signature");

                // And the Go signature must verify here.
                let pk = PublicKey::from_bytes(&hex_bytes(f[4])).unwrap();
                assert!(pk.verify(&msg, &hex_bytes(f[5])));
            }
            other => panic!("unknown vector kind {other}"),
        }
    }
    for kind in [
        "field_mul",
        "field_inv",
        "field_sqrt",
        "scalar_mul",
        "scalar_inv",
    ] {
        assert_eq!(counts[kind], 40, "{kind}");
    }
    assert_eq!(counts["base"], 25);
    assert_eq!(counts["mult"], 25);
    assert_eq!(counts["dmult"], 25);
    assert_eq!(counts["schnorr"], 60);
}
