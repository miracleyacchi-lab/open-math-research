#!/bin/bash
# Partial restore base: exact prior loader, plus four latest fixed row154 providers.
set -euo pipefail
R=$1
P="$R/h3-dot-integration-candidates/f963-exact-final-trim-clean-restore-source2039-v1/verified-base-path.sh"
test "$(sha256sum "$P"|cut -d' ' -f1)" = bb94ba32252d3c404c804f5d2233ab6ad732c5bb4b6110b1c59ca7cf680ca33e
source "$P" "$R"
I=$R/h3-dot-integration-verified
R0=$R/h3-dot-integration-verified/row154-pair10-structural-v4-2039-v1
(cd "$R0";printf '%s  %s\n' '87fbc4a69a38aee6b43add386ca166182b0ef21013fa951e1ad9e928b0d3b4bf' 'ROW154-PAIR10-V4-ACCEPTED.sha256'|sha256sum -c -;sha256sum -c "ROW154-PAIR10-V4-ACCEPTED.sha256" >/dev/null)
R1=$R/h3-dot-integration-verified/row154-pair11-structural-v4-2039-v1
(cd "$R1";printf '%s  %s\n' '0fa0dfb6e7edfacbf9753067e989df7951717d9595a56cd353709784863adae9' 'ROW154-PAIR11-V4-ACCEPTED.sha256'|sha256sum -c -;sha256sum -c "ROW154-PAIR11-V4-ACCEPTED.sha256" >/dev/null)
R2=$R/h3-dot-integration-verified/row154-sm27source-v2-2039-v1
(cd "$R2";printf '%s  %s\n' '0a13f8b041c1a7745d11d0f1eff85cbc2e327528e46682a638dfdc60cfba63c5' 'ROW154-SM27SOURCE-V2-ACCEPTED.sha256'|sha256sum -c -;sha256sum -c "ROW154-SM27SOURCE-V2-ACCEPTED.sha256" >/dev/null)
R3=$R/h3-dot-integration-verified/row154-coordinate-target-2039-v1
(cd "$R3";printf '%s  %s\n' '09d49f320a6a208f0f70948c3cd9471e4308bbbac8c4efb026fefb9ba003da33' 'ROW154-COORDTARGET-ACCEPTED.sha256'|sha256sum -c -;sha256sum -c "ROW154-COORDTARGET-ACCEPTED.sha256" >/dev/null)
export F154_BASE_LEAN_PATH="$R0:$R1:$R2:$R3:$F963_BASE_LEAN_PATH"
