# Fixtures

`dlp.so`: the MagicBlock delegation program (`DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh`),
dumped from devnet on 2026-12-16 with Solana CLI 4.1.2:

```sh
solana program dump -u devnet DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh harness/fixtures/dlp.so
```

- size: 398248 bytes
- sha256: `8ec3eb6ada13b8796710f30c180bc732bbfc6283454469b8e16c7422155fb467`

Re-dump and update this file when the deployed program changes; the harness tests run against it.
