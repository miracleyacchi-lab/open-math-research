#!/usr/bin/env bash
set -eu
for m in "$@"; do
  bash verify-small-2039.sh "$m"
  if ! test -f "$m.PASS" || ! sha256sum -c "$m.PASS" >/dev/null; then
    echo "STOP FIRST UNACCEPTED $m"
    exit 1
  fi
  bash verify-type-2039.sh "Check$m"
done
