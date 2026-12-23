# Cryptographic Timestamp Proof — paper_felsner-fishburn-trotter-ellipse-orders (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_felsner-fishburn-trotter-ellipse-orders (v5)`
- **Proof Package Generated:** `2026-12-23 05:54:39 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cde5867ff7867f0a84b729bdb5cfc1ecffc1d6a5fdb05bf4a9f640db2c0e9b79`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:54:38 UTC** (signed by DigiCert, serial `0xBABBB867E952EAE649C8CFF21E47A961`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 05:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.pdf` | 1,376,977 | `3822aa9b608de34e652f4b0e98da862b0226c72cfaa0537d4bcb178836702088` |
| `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.tex` | 352,493 | `4eec0e6c166b4149aa04a3e337c68332549dfb6cda8b5502061cdb371b565edf` |
| `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5_source.zip` | 104,084 | `1809d46ebd6493032d108230cb9816f59b59df599c8dd3aac67542628163338d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cde5867ff7867f0a84b729bdb5cfc1ecffc1d6a5fdb05bf4a9f640db2c0e9b79`) at **`2026-12-23 05:54:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.pdf.tsr` certifies `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.pdf` (SHA-256 `3822aa9b608de34e652f4b0e98da862b0226c72cfaa0537d4bcb178836702088`) at **`2026-12-23 05:54:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cde5867ff7867f0a84b729bdb5cfc1ecffc1d6a5fdb05bf4a9f640db2c0e9b79`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.pdf.ots` certifies `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.pdf` (SHA-256 `3822aa9b608de34e652f4b0e98da862b0226c72cfaa0537d4bcb178836702088`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25553790
- **GitHub:** https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25553790`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.pdf` and `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
