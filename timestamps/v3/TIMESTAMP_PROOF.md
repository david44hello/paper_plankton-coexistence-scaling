# Cryptographic Timestamp Proof — paper_plankton-coexistence-scaling (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_plankton-coexistence-scaling (v3)`
- **Proof Package Generated:** `2026-12-23 14:52:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c8743e4c7103363f771b3a8c780856197ed911a5b9c1ddc08fa41aba7d1a0be5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:52:06 UTC** (signed by DigiCert, serial `0x706D31B6A2FE8CDC29BBC71EC1CF66B6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:52 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `plankton_coexistence_scaling_v3.pdf` | 735,849 | `d292365561ff46466bbda313f3d466bb8bd65532a4a8d49bc2a485d5c6bec929` |
| `plankton_coexistence_scaling_v3.tex` | 114,505 | `3a2500b0ed9a87d1b207d9707000f9ae6027250a3401158c7570892fbc2cb057` |
| `plankton_coexistence_scaling_v3_source.zip` | 40,614 | `42bc4ff702d2a678ec874a11caa4817db9dc2e9d544b81c060a781f7da3aba0e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c8743e4c7103363f771b3a8c780856197ed911a5b9c1ddc08fa41aba7d1a0be5`) at **`2026-12-23 14:52:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `plankton_coexistence_scaling_v3.pdf.tsr` certifies `plankton_coexistence_scaling_v3.pdf` (SHA-256 `d292365561ff46466bbda313f3d466bb8bd65532a4a8d49bc2a485d5c6bec929`) at **`2026-12-23 14:52:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c8743e4c7103363f771b3a8c780856197ed911a5b9c1ddc08fa41aba7d1a0be5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `plankton_coexistence_scaling_v3.pdf.ots` certifies `plankton_coexistence_scaling_v3.pdf` (SHA-256 `d292365561ff46466bbda313f3d466bb8bd65532a4a8d49bc2a485d5c6bec929`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25569053
- **GitHub:** https://github.com/david44hello/paper_plankton-coexistence-scaling/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25569053`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_plankton-coexistence-scaling/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_plankton-coexistence-scaling`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_plankton-coexistence-scaling (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `plankton_coexistence_scaling_v3.pdf` and `plankton_coexistence_scaling_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
