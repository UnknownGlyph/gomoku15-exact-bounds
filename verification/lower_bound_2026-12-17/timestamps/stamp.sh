#!/bin/sh
# Run on a machine with internet access, inside this timestamps/ directory.
set -e
openssl ts -query -data LOWER_VERIFY_MANIFEST.sha256 -sha256 -cert -no_nonce -out LOWER_VERIFY_MANIFEST.tsq
curl -sS -H "Content-Type: application/timestamp-query" --data-binary @LOWER_VERIFY_MANIFEST.tsq -o digicert.tsr http://timestamp.digicert.com
curl -sS -H "Content-Type: application/timestamp-query" --data-binary @LOWER_VERIFY_MANIFEST.tsq -o sectigo.tsr https://timestamp.sectigo.com
for t in digicert sectigo; do openssl ts -verify -in $t.tsr -data LOWER_VERIFY_MANIFEST.sha256 -CAfile /etc/ssl/certs/ca-certificates.crt; done
ots stamp LOWER_VERIFY_MANIFEST.sha256
