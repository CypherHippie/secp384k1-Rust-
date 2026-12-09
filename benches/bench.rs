//! Micro-benchmarks, with no dependencies.
//!
//! ```text
//! cargo bench                 # everything
//! cargo bench -- scalar_mult  # only names containing the filter
//! ```
//!
//! Each case runs for about 300 ms after a short warm-up and reports the mean
//! time per call. This is a timing aid, not a statistics package: run it on
//! an otherwise idle machine and compare runs on the same machine only.

use std::hint::black_box;
use std::time::{Duration, Instant};

use secp384k1::{
    double_scalar_mult, multi_scalar_mult, multi_scalar_mult_simple, multi_scalar_mult_with_window,
    scalar_base_mult, scalar_mult, scalar_mult_plain, AffinePoint, Blinding, FieldVal, PrivateKey,
    Scalar,
};

fn bench<F: FnMut()>(filter: &Option<String>, name: &str, mut f: F) {
    if let Some(flt) = filter {
        if !name.contains(flt.as_str()) {
            return;
        }
    }
    // Warm up and pick an iteration count that takes about 10 ms.
    let mut iters = 1u64;
    loop {
        let t = Instant::now();
        for _ in 0..iters {
            f();
        }
        if t.elapsed() > Duration::from_millis(10) || iters > 1 << 30 {
            break;
        }
        iters *= 4;
    }
    let target = Duration::from_millis(300);
    let mut total = Duration::ZERO;
    let mut count = 0u64;
    while total < target {
        let t = Instant::now();
        for _ in 0..iters {
            f();
        }
        total += t.elapsed();
        count += iters;
    }
    let ns = total.as_nanos() as f64 / count as f64;
    if ns >= 10_000.0 {
        println!("{name:<28} {:>10.2} us/op", ns / 1000.0);
    } else {
        println!("{name:<28} {ns:>10.1} ns/op");
    }
}

fn main() {
    let filter = std::env::args().skip(1).find(|a| !a.starts_with('-'));

    let x = FieldVal::from_bytes_reduced(&[0x5a; 48]).0;
    let y = FieldVal::from_bytes_reduced(&[0xc3; 48]).0;
    let k = Scalar::from_bytes_reduced(&[0x77; 48]).0;
    let l = Scalar::from_bytes_reduced(&[0x31; 48]).0;
    let p: AffinePoint = scalar_base_mult(&Scalar::from_bytes_reduced(&[0x42; 48]).0).to_affine();
    let q: AffinePoint = scalar_base_mult(&k).to_affine();

    let f = &filter;
    bench(f, "field_mul", || {
        black_box(black_box(&x) * black_box(&y));
    });
    bench(f, "field_square", || {
        black_box(black_box(&x).square());
    });
    bench(f, "field_add", || {
        black_box(black_box(&x) + black_box(&y));
    });
    bench(f, "field_inverse_ct", || {
        black_box(black_box(&x).inverse());
    });
    bench(f, "field_inverse_var", || {
        black_box(black_box(&x).inverse_var());
    });
    bench(f, "field_sqrt", || {
        black_box(black_box(&x).square().sqrt());
    });
    bench(f, "scalar_mul", || {
        black_box(black_box(&k) * black_box(&l));
    });
    bench(f, "scalar_inverse_ct", || {
        black_box(black_box(&k).inverse());
    });
    bench(f, "scalar_inverse_var", || {
        black_box(black_box(&k).inverse_var());
    });

    let pj = scalar_base_mult(&k);
    bench(f, "point_double", || {
        black_box(black_box(&pj).double());
    });
    bench(f, "point_add_affine", || {
        black_box(black_box(&pj).add_affine(black_box(&q)));
    });
    bench(f, "scalar_base_mult", || {
        black_box(scalar_base_mult(black_box(&k)));
    });
    bench(f, "scalar_mult", || {
        black_box(scalar_mult(black_box(&k), black_box(&p)));
    });
    bench(f, "scalar_mult_no_endo", || {
        black_box(scalar_mult_plain(black_box(&k), black_box(&p)));
    });
    bench(f, "double_scalar_mult", || {
        black_box(double_scalar_mult(
            Some(black_box(&k)),
            black_box(&p),
            Some(black_box(&l)),
        ));
    });

    let key = PrivateKey::from_bytes(&[0x11; 48]).unwrap();
    let mut msg = [0u8; 32];
    let sig = key.sign(&msg, None).unwrap();
    let pubkey = key.public_key().clone();
    let xb = pubkey.to_bytes();
    bench(f, "schnorr_sign", || {
        msg[0] = msg[0].wrapping_add(1);
        black_box(key.sign(black_box(&msg), None).unwrap());
    });
    let msg0 = [0u8; 32];
    bench(f, "schnorr_verify", || {
        assert!(pubkey.verify(black_box(&msg0), black_box(&sig)));
    });
    bench(f, "parse_public_key", || {
        black_box(secp384k1::PublicKey::from_bytes(black_box(&xb)).unwrap());
    });

    let blind = Blinding::new(&[0x99; 48]);
    let rnd = [0x5a; 48];
    bench(f, "schnorr_sign_blinded", || {
        msg[0] = msg[0].wrapping_add(1);
        black_box(
            key.sign_blinded(black_box(&msg), None, &blind, &rnd)
                .unwrap(),
        );
    });

    // Multi-scalar multiplication and batch verification at several sizes.
    let mut seed = 1u64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed
    };
    for n in [2usize, 4, 8, 16, 32, 64, 128, 256, 512, 1024] {
        let ks: Vec<Scalar> = (0..n)
            .map(|_| {
                let mut b = [0u8; 48];
                for c in b.chunks_mut(8) {
                    c.copy_from_slice(&next().to_le_bytes()[..c.len()]);
                }
                Scalar::from_bytes_reduced(&b).0
            })
            .collect();
        let ps: Vec<AffinePoint> = (0..n)
            .map(|i| scalar_base_mult(&Scalar::from_u64(i as u64 + 3)).to_affine())
            .collect();
        let name = |s: &str| format!("{s}_{n}");
        if std::env::var("MSM_TUNE").is_ok() {
            for c in 2..=10 {
                bench(f, &name(&format!("msm_c{c}")), || {
                    black_box(multi_scalar_mult_with_window(
                        black_box(&ks),
                        black_box(&ps),
                        c,
                    ));
                });
            }
        }
        bench(f, &name("msm_pippenger"), || {
            black_box(multi_scalar_mult(black_box(&ks), black_box(&ps)));
        });
        if n <= 256 {
            bench(f, &name("msm_simple"), || {
                black_box(multi_scalar_mult_simple(black_box(&ks), black_box(&ps)));
            });
        }
    }
    for n in [2usize, 8, 32, 128, 512] {
        let keys: Vec<PrivateKey> = (0..n)
            .map(|i| PrivateKey::from_bytes(&[(i % 250) as u8 + 1; 48]).unwrap())
            .collect();
        let msgs: Vec<[u8; 32]> = (0..n).map(|i| [i as u8; 32]).collect();
        let sigs: Vec<_> = keys
            .iter()
            .zip(&msgs)
            .map(|(k, m)| k.sign(m, None).unwrap())
            .collect();
        let items: Vec<_> = keys
            .iter()
            .zip(&msgs)
            .zip(&sigs)
            .map(|((k, m), s)| (k.public_key(), &m[..], s))
            .collect();
        bench(f, &format!("verify_batch_{n}"), || {
            assert!(secp384k1::verify_batch(black_box(&items)));
        });
        bench(f, &format!("verify_single_x{n}"), || {
            for (k, m, s) in &items {
                assert!(k.verify(black_box(m), black_box(s)));
            }
        });
    }
}
