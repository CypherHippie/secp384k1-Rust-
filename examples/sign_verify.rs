//! Signs a message and verifies the signature.
//!
//! Run with: `cargo run --release --example sign_verify -- "your message"`
//!
//! The key below is a fixed demonstration value that anyone can read. Never
//! use it, or this research code, to protect anything real.

use secp384k1::{PrivateKey, PublicKey};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let message = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "hello".to_string());

    let key = PrivateKey::from_bytes(&[7u8; 48]).expect("demo key is in range");
    // `None` selects deterministic signing.
    let signature = key.sign(message.as_bytes(), None).expect("signing");

    // A verifier only needs the 48-byte public key.
    let public = PublicKey::from_bytes(&key.public_key().to_bytes()).expect("public key");

    println!("message:    {message}");
    println!("public key: {}", hex(&public.to_bytes()));
    println!("signature:  {}", hex(&signature));
    println!(
        "verifies:   {}",
        public.verify(message.as_bytes(), &signature)
    );
    println!(
        "verifies for a different message: {}",
        public.verify(b"something else", &signature)
    );
}
