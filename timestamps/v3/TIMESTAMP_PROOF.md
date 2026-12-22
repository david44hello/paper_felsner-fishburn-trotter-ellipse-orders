# Cryptographic Timestamp Proof — paper_felsner-fishburn-trotter-ellipse-orders (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_felsner-fishburn-trotter-ellipse-orders (v3)`
- **Proof Package Generated:** `2026-12-22 15:42:44 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0da0ef95239d315d3558e471ff42ff0945e035456c5077037edbb01ee52a104f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:42:38 UTC** (signed by DigiCert, serial `0x34F8957EAAE1B573373E630A941A2A9C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3.pdf` | 1,208,455 | `e4e6358c3635e24b4f8663f38090f523c52e5bbaf1f2c14256f19abd01729f67` |
| `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3.tex` | 249,181 | `3eeae2f08953f56db49128040a227bed6ce25b9cbd5aaae5f980056be963c149` |
| `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3_source.zip` | 74,280 | `cbff4397a7d3766e374cf3be86e1a38fe2530e3c4a21951d776e49d2bcbed1a7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0da0ef95239d315d3558e471ff42ff0945e035456c5077037edbb01ee52a104f`) at **`2026-12-22 15:42:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3.pdf.tsr` certifies `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3.pdf` (SHA-256 `e4e6358c3635e24b4f8663f38090f523c52e5bbaf1f2c14256f19abd01729f67`) at **`2026-12-22 15:42:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0da0ef95239d315d3558e471ff42ff0945e035456c5077037edbb01ee52a104f`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3.pdf.ots` certifies `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3.pdf` (SHA-256 `e4e6358c3635e24b4f8663f38090f523c52e5bbaf1f2c14256f19abd01729f67`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25530944
- **GitHub:** https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25530944`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3.pdf` and `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
