#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${H3_LEAN_BASE:?export H3_LEAN_BASE to directory containing lean/ and cached mathlib/}"
base="$H3_LEAN_BASE"
ML=$base/mathlib
export PATH=$base/lean/bin:$PATH
p=$(printf ':%s/.lake/build/lib/lean' "$ML" "$ML"/.lake/packages/*)
export LEAN_PATH=$PWD:$PWD/deps:$PWD/port$p
# Compile each real import before dependent modules in one process at a time.
declare -A seen
check(){
 local name="$1" file f
 [[ -z "${seen[$name]:-}" ]] || return 0
 seen[$name]=1
 for f in "$name.lean" "deps/$name.lean" "port/$name.lean";do
  if [[ -s "$f" ]];then file="$f";break;fi
 done
 if [[ -z "${file:-}" ]];then echo "missing local $name"; return 1;fi
 while IFS= read -r imp; do
  case "$imp" in Mathlib*|Lean*|Init*|Std*) ;; *) check "$imp";; esac
 done < <(awk '$1=="import"{print $2}' "$file")
 if [[ ! "$name.olean" -nt "$file" ]];then
  echo "building $name"
  timeout 55s lean -DwarningAsError=true -M3350 -j1 -o "$name.olean" "$file" >"$name.log" 2>&1 || { cat "$name.log"; return 1;}
 fi
}
for t in "$@";do check "$t";done
