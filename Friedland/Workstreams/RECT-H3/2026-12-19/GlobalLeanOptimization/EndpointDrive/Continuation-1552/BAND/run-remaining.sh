#!/usr/bin/env bash
set -eu
B=${1:?workspace}; shift
S=$(dirname "$(realpath "$0")")
for i in "$@"; do
  bash "$S/replay.sh" "$B" "BandPhysicalMark${i}1552"
done
