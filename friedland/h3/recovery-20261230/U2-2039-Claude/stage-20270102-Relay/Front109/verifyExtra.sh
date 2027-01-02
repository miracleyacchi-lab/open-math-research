#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-replay}" in
  hash) sha256sum -c --quiet EXTRA_SHA256SUMS; exit ;;
  replay) sha256sum -c --quiet EXTRA_SHA256SUMS ;;
  rebuild) grep -v '\.olean$' EXTRA_SHA256SUMS | sha256sum -c --quiet - ;;
  *) echo 'bash verifyExtra.sh [hash|replay|rebuild]' >&2; exit 2 ;;
esac
source ./env
lean --version | grep -F '4.33.1'
while read -r name; do
  if [[ ${1:-replay} = replay ]]; then leanchecker -v "$name"
  else bash ./runc "$name"; fi
done <extra-modules.txt
