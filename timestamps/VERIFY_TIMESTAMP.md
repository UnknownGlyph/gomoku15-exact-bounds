# Cryptographic Proof of Publication Time (v1.0.0)

This directory contains independently verifiable, non-forgeable cryptographic proofs of existence for release commit `2c9f865199976df07a8daf6372f1f2365d968362` of `UnknownGlyph/gomoku15-exact-bounds`.

## Anchored Artifact
- File: `RELEASE_MANIFEST_v1.0.0.sha256` (contains the Git commit SHA-1, Git tree SHA-1, deterministic `git archive` TAR SHA-256, and per-file SHA-256 of all 41 tracked files in commit `2c9f865199976df07a8daf6372f1f2365d968362`).
- Manifest SHA-256: `95243bc582ac99c89d47d2bdc965df5b83180353cf0173fac8a987e1f3458545`

## Independent Proofs Included

1. **RFC 3161 Trusted Timestamp #1 — DigiCert Global Root CA (`digicert.tsr`)**
   - Signed Time (UTC): `2026-12-13 17:42:59 GMT`
   - Serial Number: `0xA3F3581A037CDD2D6A5F3C18D93E459A`
   - Offline Verification:
     ```bash
     openssl ts -verify -in digicert.tsr -data RELEASE_MANIFEST_v1.0.0.sha256 -CAfile /etc/ssl/certs/ca-certificates.crt
     ```
2. **RFC 3161 Trusted Timestamp #2 — Sectigo Global Root CA (`sectigo.tsr`)**
   - Signed Time (UTC): `2026-12-13 17:43:32 GMT`
   - Serial Number: `0xA5D6C486575A5DE919E412D57E05A862D9F8493C`
   - Offline Verification:
     ```bash
     openssl ts -verify -in sectigo.tsr -data RELEASE_MANIFEST_v1.0.0.sha256 -CAfile /etc/ssl/certs/ca-certificates.crt
     ```
3. **Decentralized Bitcoin Blockchain Anchoring — OpenTimestamps (`RELEASE_MANIFEST_v1.0.0.sha256.ots`)**
   - Submitted to 4 independent OpenTimestamps calendar pools (`a.pool.opentimestamps.org`, `b.pool.opentimestamps.org`, `a.pool.eternitywall.com`, `ots.btc.catallaxy.com`).
   - Upgrade & Verify against Bitcoin mainnet blocks (after ~1–2 hours confirmation):
     ```bash
     ots upgrade RELEASE_MANIFEST_v1.0.0.sha256.ots
     ots verify RELEASE_MANIFEST_v1.0.0.sha256.ots
     ```
4. **Software Heritage Public Archive (`swh_save_receipt.json`)**
   - Accepted archival request ID `2757490` (`2026-12-13T17:43:26.937413+00:00`), verifiable at:
     `https://archive.softwareheritage.org/api/1/origin/save/2757490/`
5. **GitHub Server-Side Timestamps**
   - Repository `created_at`: `2026-12-13T17:37:32Z`
   - Initial commit `pushed_at`: `2026-12-13T17:38:08Z`
