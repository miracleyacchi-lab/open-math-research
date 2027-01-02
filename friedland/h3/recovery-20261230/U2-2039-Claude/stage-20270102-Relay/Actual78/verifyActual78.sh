#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-hash}
case "$mode" in hash|replay|all|rebuild|rows|source) ;; *) exit 2;; esac
if [[ "$mode" = source ]];then sha256sum -c --quiet SHA256_SOURCE_ACTUAL78;exit 0;fi
if [[ "$mode" != rebuild && "$mode" != rows ]];then
  bash verifyShared77.sh hash
  sha256sum -c --quiet SHA256_ACTUAL78
fi
if [[ "$mode" = hash ]];then echo 'Actual78 and its parent checksums match';exit 0;fi
source ./env
lean --version | grep -F '4.33.1'
if [[ "$mode" = rows ]];then
  if [[ ! -f LargeBox78.csv ]];then
    d=$(mktemp -d)
    trap 'rm -rf "$d"' EXIT
    g++ -O3 -std=c++17 scan78.cpp -o "$d/scan"
    "$d/scan" all >"$d/rows"
    cp -n "$d/rows" LargeBox78.csv
  fi
  echo 'a7e5909af5c2f4749021683a6116d7a73e15cc81e9b484f2155682a08abc9b36  LargeBox78.csv'|sha256sum -c
  bash runboxes78
  exit 0
fi
mapfile -t w <WORK78
mapfile -t f <FAB78
if [[ "$mode" = rebuild ]];then
  bash runc "${w[@]}"
  bash fabrun "${f[@]}"
  exit 0
fi
P="$TOP/fabproof"
while IFS= read -r dir;do P="$P:$TOP/$dir";done <prev1716/LEGACY-OLD-PROVIDER-LOCATIONS.txt
export LEAN_PATH="$P:$LEAN_PATH"
if [[ "$mode" = replay ]];then
  w=(U2Simultaneous78 U2Incidence79 U2Final79 U2Criterion79 U2Final80 U2Dense81 U2Previous81 U2Final81)
  f=(Thin78 Tables79 Frontier79 Scope79 Scope80 Scope81)
fi
(cd work;for m in "${w[@]}";do leanchecker -v "$m";done)
(cd fabproof;for m in "${f[@]}";do leanchecker -v "$m";done)




