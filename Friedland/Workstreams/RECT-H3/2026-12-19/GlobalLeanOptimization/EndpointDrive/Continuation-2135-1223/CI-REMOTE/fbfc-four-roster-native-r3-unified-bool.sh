#!/usr/bin/env bash
# R3 new same-owner dominance, exact unified negative Bool and one new FA point; R2 actual5 and selected10/pure8 load-only.
# All prior pure/Fin/Core and affine raw accepted, exact pinned; no old proof replay, no new geometry.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-four-roster-native-r3-unified-bool'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-four-native-roster-r3.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_Floor_Div_List_Basic_Ring_Pi lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -k "$W"
awk '/^MemAvailable:/{seen=1; if($2<4450000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c - | tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$W"
export LEAN_KERNEL_PATH="$W"
lean --version | tee lean.version
grep -F "version $LVER," lean.version
test "$(command -v lean)" = "$W/lean-$LVER-linux/bin/lean"
test "$(command -v leanchecker)" = "$W/lean-$LVER-linux/bin/leanchecker"
(
  cd "$W/lean-$LVER-linux/lib/lean"
  printf '%s  %s\n' 9ed3667be31b6ce04b831418a8bc9e99c44804b8ddaf52f6ebbdebfd26d8409e Init.olean c94f010d3e1d6d4e6dc45c23fd61b0ad1e6e16b9f3e122233831303fdf9e553b Init/Data/Nat/Div/Lemmas.olean | sha256sum -c -
) | tee standard-check.log
emit_verified_return() {
  local a="$1" n="$2" bytes sha p ps pn pc
  bytes=$(wc -c < "$a");sha=$(sha256sum "$a"|cut -d' ' -f1)
  if (( bytes<=1048576 ));then
    printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$n" "$bytes" "$sha"
    base64 -w 3000 "$a" | sed 's/^/H3_ARTIFACT_CHUNK /'
    printf '\nH3_ARTIFACT_END %s\n' "$sha"
  else
    # Numbered pieces (600,000 bytes or less), ordered and aggregate checked.
    split -b 600000 -d -a 3 "$a" "$a.part"
    local -a parts=("$a".part[0-9][0-9][0-9])
    pc=${#parts[@]}
    [[ "$pc" -ge 2 ]]
    [[ "$(cat "${parts[@]}" | sha256sum | cut -d' ' -f1)" == "$sha" ]]
    printf 'H3_ARTIFACT_AGGREGATE_BEGIN %s %s %s %s\n' "$n" "$bytes" "$sha" "$pc"
    for p in "${parts[@]}"; do
      ps=$(sha256sum "$p"|cut -d' ' -f1);pn=$(wc -c < "$p")
      (( pn<=600000 && pn>0 ))
      printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$p")" "$pn" "$ps"
      base64 -w 3000 "$p" | sed 's/^/H3_ARTIFACT_CHUNK /'
      printf '\nH3_ARTIFACT_END %s\n' "$ps"
    done
    printf 'H3_ARTIFACT_AGGREGATE_END %s %s %s\n' "$n" "$sha" "$pc"
  fi
}

cat > requested-source-pins.json <<'SOURCE_PINS'
{
  "source_sha256": "31ea2d15f92fc28a52f66f81ee8bd07d294602f8859a137ff3340463524b9ee3",
  "source_bytes": 7412,
  "pure8_archive_sha256": "5c2d4392b7ec7c8370ed339985e3a3979eed9b97b6ada854ef340ed4afb0849b",
  "pure8_git_commit": "56efcec079b8523f15160d81837084553bd7cc0d",
  "pure8_path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/Local-Init-R2-20261229-H3-Original-Four-Roster-Actual-Eight-Canonical-AllOwner-Finite-Scalar-Equivalences-Strict-Type-Independent-K-Init-R2-Dec29.tar.xz.b64.txt",
  "pure8_raw_sha256": "c0d7cf0326408be8140761d592f1a4778e55328c18c8ebdf1d76b6116c8c06eb",
  "standard_table_exact_archive": {
    "commit": "cf2fb3a8035c304a28f6356bd8039fe61acd27dd",
    "file": "161622206302-H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "35acc456514401e477c3900e0bc47375f14af28e59847bea9dfd74ad68faa6cb",
    "members": 23,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_width_free_original_canonical_same_all_owner_packets=accepted;",
    "raw": {
      "complete-2601-proof-facets-pins.tsv": "29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c",
      "FBFCSelectedOriginalNativePacketProofsDec28.olean": "ccaa9f39e5a81515ba6a6bc44c6bc28475c03c5c937f537ff8e376a190d377e5",
      "U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28.olean": "7eef653811262484f847ae5d26cd225f97f4f1cac0ab2e90d49f4abbf7fda2be"
    },
    "source": {}
  },
  "retpath": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/",
  "selected10_actual_load_only": {
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162243666744-H3-Exact-Only-Ten-Original-Four-Roster-Native-Data-ConstantInfo-Grafted-Kernel-Generated-Exact-Type-Independent-K-Dec29R1.tar.xz.b64.txt",
    "archive_sha256": "b8148fe5d4c041c1d587cb23c5e1f04898ed831dc5c820f31ecc945547a8ce53",
    "bytes": 20124,
    "raw_sha256": "b90092ef8a469d0a72565f834eb335f2e090f5473045f13c7ff724eabf634430",
    "raw_bytes": 48464,
    "members": 22,
    "git_blob": "53a638b31912aa697b557dda98a5fdf4145688d1"
  },
  "R2_actual_five_load_only": {
    "commit": "464b558150416845f947d5605e1d6da3fcb8cc33",
    "entries": [
      {
        "module": "ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualCanonicalFourRosterCommonExactOwnerFiniteBoolCoreDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 188352,
        "archive_sha256": "25ee1d49ab75e5c26878953f5c5d852b297d90897084a5edbff858d96be6768b",
        "raw_sha256": "ea85bfa8003ee36bfaf1bc7ac63d5fc3ce443e181ea40d77230d9f4b3040bfc3",
        "raw_bytes": 856240,
        "member_count": 19,
        "type_count": 8,
        "git_blob": "550c95e138c716ee5329ad247250d4f535b6a683"
      },
      {
        "module": "ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualMixedOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 60792,
        "archive_sha256": "48e4fc201d4372a1f0b7033278768ceb83ab1a68f42a45f50784476a4d121b82",
        "raw_sha256": "e32c796758f5a058a3edb0231eb28855674640e20ca58107b48b608899199ee4",
        "raw_bytes": 223600,
        "member_count": 19,
        "type_count": 2,
        "git_blob": "915af910f1435d4907f99f8ef89b1b860d928a38"
      },
      {
        "module": "ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualOneOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 69768,
        "archive_sha256": "1212f7bc3e7a39268d4e80453e26839d93c591dd4857f1147535735de1ba68ca",
        "raw_sha256": "17b1e91dab8a4f1ec0898222d61d9f3e5d08cdae5edee05cd829ab0dc5e97a61",
        "raw_bytes": 259640,
        "member_count": 19,
        "type_count": 2,
        "git_blob": "2fe37081576c343f964e852a6c489a8abe9967d4"
      },
      {
        "module": "ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualEitherOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 69556,
        "archive_sha256": "311bbd9196356259944c1f757c15c4884807a2f4aa3b0531b92d29d602346672",
        "raw_sha256": "fda5642b3de1bfc96c1f822c0f3485e6b34fb56f46aaee89f409aa4c4b9a5ffa",
        "raw_bytes": 259752,
        "member_count": 19,
        "type_count": 2,
        "git_blob": "ef15f5f97d2fa26645782d0c435196b13d53a90f"
      },
      {
        "module": "ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29",
        "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162282359488-H3-Four-Roster-ActualAnyOriginalRosterHitExactCanonicalNativeConsumerDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
        "bytes": 69816,
        "archive_sha256": "a7650b8018b6ae4366f9462d30961f8bdd1fd42c78c0fefeb17d228c21f60725",
        "raw_sha256": "dc04f06d3f9baf3a4d5fe16cad39b548de9e5ed3d838e516250f16753820868d",
        "raw_bytes": 259584,
        "member_count": 19,
        "type_count": 2,
        "git_blob": "be8990c04aa16ffb6db06015f993f531c1fb914f"
      }
    ]
  },
  "new_mathlib_extra_source": {
    "path": "Mathlib/Data/Fintype/Pi.lean",
    "sha256": "3621d016ef00906a9538347e3565bc44f5fe22210006ba64009b183c8ff6338f"
  },
  "source_module_sha256": {
    "ActualFA13x13x48Rank113AllFourOriginalNonhitsDec29.lean": "c407217bfcf44fe532836f6a05091758c1a082b44e9822f65d752e130c0edf89",
    "ActualNativeBox193AndBoxExcept199UnifiedFourRosterBoolConsumerDec29.lean": "6324d368eb92ef3a5c0f732d002021f54ce318e9b746a5deb2d28229a33f4729",
    "ActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29.lean": "4efbe537043b07e8a8b5c0cda6fa7157edfccd30def058bd192f2cf67534017e",
    "ActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29.lean": "875a819f142bf2e070847183e32ae23fb2f1f2d16184b923f8d4eb1ae00ccfb6",
    "AuditActualFA13x13x48Rank113AllFourOriginalNonhitsDec29.lean": "51010ddbea7ddb67a6396c4c1f94e0d5265b26e89a281033d8843b3b9d6fd9c8",
    "AuditActualNativeBox193AndBoxExcept199UnifiedFourRosterBoolConsumerDec29.lean": "f9c78acaef8f9903e80975efba7973c0f95ccf8cf1b6786aab8cdeedd9780e4d",
    "AuditActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29.lean": "4f79377897f9f8c2b8a492ed3700eb37644d00e4888842faf601b5f23227a1be",
    "AuditActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29.lean": "acca456840d832205c1a536e2819a4ef745ec52c18e9f1db388e554186be682c"
  }
}
SOURCE_PINS
cat > exact-source.tar.xz.b64 <<'SOURCES'
/Td6WFoAAATm1rRGAgAhARYAAAB0L+Wj4Mf/HLJdACCYyod/ElLqWzpWHMZ21HPfDUtSLCG+XKNe3T87HmByJ8ENi2aCz3NvMLwTywntd2ZnM9pAdmUjStkrun39pjE0HgEGNANoVEL0pFXolFsoUUvo/3rDtf7ihJAiHQE5R/uPIHk13syvoYOuV1XuVtwKdMKF5I7sID52sL4klJDDEb5bkAHnNodI4oOlYuNJGvluLbbcEMXh6OBUDvUk7A+V95r9/G487FSzUe6wo8FPcn1J0jTxGpbcN9cdIpoFU4sfQBx9hAKMxWGAJrz+zs7OobQ7telYDHbj5jGqKWrhZQ+ru39fCkOp+bOyvjqevLMz62eY6F3mQBYCDukRNcRg4aftS4Ls/mbD03BjiwQDqHyfZ3TMwua7UMeGCLDVxOmFP1IROKvYlwJ6n8GbYB+he2GpVK/ISuzBw9YA4jnZyv1oPSNR+rTqS2FsevkXYFX24cXRPlAgfXibPFnrtyX6SUcDnqyXlUQynB8SD6HZ+uLQA7G1q3VraBB1MHl0cgi8eLd1BV65SG4aGS9QmcrlRRf6i14XNH90EiEKs+fuDmp7lNeJ6CtEQ2tiZpbe/c3mvpI+OeCqzDYnXdgX9EO2I/dofc1PkZF0u+ZXn7PTJ9v3ZBMAaF0LllN3CdZjBJwmN2QCA8hvpPWz56ZiL0bvGA3VX7rN1l/7khy6AJx30oL7nrWKxZIwSCHHjvmAUpc2zJQrHz7XR12XnVbTAi3deD7rc3irkZ8wzqWIkmWpd/l4BqKh98b17BoAqxGIA8gFfMIQZ0uElm7JcFIEcVSEdLuvYo3yYvULPuLvRh+AJ+yaNACABfRKCOcfVgutaMQkpazTj4AdBFe1tl48Wr1QSLhSyFxMohwpBnpjTTAkIYHDJSD7+ZltpmetU7TagkQxPMuoMT4T8VwqWU2/okUFty7D6esiXmUgjzAwoVJzdlPBF52CxjAzYgoSIvwM
b9nuN2qVv7plDRnVyPHd46ZGKxr086ydqtPoHPNVgbQF+TYoJflyvQpWObpzgG1CbzaJw7AKUOD4OQxykUSWKfYDrfWllcFc/zF1ZF9OOcncifpk3SeZGgy67qMJhivf8E18wkC2HxC5AH8NOVnaNEsgUVA0sAX0a77jxrBvnfcSi+KS/MRZjZUvhXrRrcccI8KPeoWFk9W3XaLtxbKOIucHypXJGx8j6QEz+45Xin9IXFLRNEE12yKcoC15qtYpVekDUOVX+5U4nvB2u8fgULYN25OO4b8rnAD7DdBWJpapOtQCoLquI+LH/F5kMLUDmpClEmBIe+N5NcNSzRIdEsscBVVA7YWtffpd1BS5N0ZdChL9nyZaoMnoRAuDXPubUFyeA2XTcgAK0x7WtjWnc5nIeT8inYLW24+91VpHpPw6Syapn2/G/ZJvqiM04jYPprWw99cYHaYObvfnlC4Qtp6TLavP+HslgNXY9DI8PtDBBgfIarpIQM/PLNhDNFKCZ7MMGi0jr6G86ZXc7Z91bGe5/VACI2Da9S6hw8ibOnzHxHZkdxYXMGFb/hEjCog+1+WOYEnNyYRP7n8U7O4TD57zgIEV2EMyl8M3vwk5Z+dh6k8ZyZ70n5OePsm9euWGxsrqt3WueozvxWs4r2enfgvb6G5XlbV8ValI7fVCmuZZlkJlNVmg/QzWNe2eARkU568VfSOuzU4BXZEK+bgLy1F7RGgf0K2JYvXyGGKpwRYdBao25EDyKDdXiQ+KZvjehaZ1Ddx+knvfB7xXvek9ZGtOkQmRaewjqRYTJp4qE3cL33o39G88vx6w8aiqbOh5FlPKeSNtlE9F6sUeR3tOWqQjH2pkc+w3NWrB/gYFa892q1+X5NWX2aXZ24KstRmQsO2pjeV1ZxyRnVK60rDjvKTWhPSTfPpSOmMY98KPNn3hjuboMxSMWIP9Ey+FEne301zoIaKT+2BD11kJkBdvwMiDujvhRg4FDoPqHfYg
L5nw8xWKJ+cBTFcLLgcm8xuYoWBVjblvMbULiEgPopFBxyxWxJbgodcgY85ZfTqk2DNHdugmfi92ZQ9KjlP0tDbv+usdR5HpRkmguxaUvT50UAKvxGvPHDa+3Gc6Bp1cWjRGOOp+0+F3f4u+TWTN9t7B85YiuybtADqjvknkfQCKcYqwgs+3XoXs0xKprPJcSxY2M7f7x87gv7taSemdR92YdX7cA17lLxZghvRkYIxZhOrHflx0r8mfj7gSy6yc7iYvegAODZfr9/17X+uCv0NLLQ4cOusAzqqhwUfZIoRqDvaPbH/EWmLGXTCd8kChokkLV/882Ay222WzGqBEmRXDDJsbGvWrxZgeZvoBfBGgd9HAJIQSdXtD2dQjvHyZG5hB3SScF1KnX7MsRGoqzZ+rJvrkvLjDKFeusubgfn7vclYSTuaZQXQq7fEJOdpgdH9o8bVIKsq6xxLMbx+IAarMFdEzGHWB9Z34VA2zb4fLlgQkB7r84IFsTIxbihD9y0KUFaLCu1vkUv1J8c8rRmv2Ze0G+dCRxbztyUnZa533VfI63AS4SRjblLg+X0UoPvMDZhoPLUQES1O0ytTodokszhdV+7IqlJf+U3yMjNjrKovfVx+trxCWaXtP1FEZf1hElzLiq1Q4e+g7R0By/3o+x6guY2x7rvXMF3t4shGjb3jzYrDQwY4Hn9DwHN+6YzzWJz/syCNl+mpCRBTbiuVzNgN1LJIaUdEXgcrfrWxIZXeEf4DO9nsj8rQ7i3D2Y9+vs600ggBoWLOdEgEKGlz+/2C/f0hcgGsBflgUEPATTZycw/11oStUtp6jtcAbfM/l55mT57g3htK5p5De/7hQ5OxsnlaSvM8ypKFjn+PWI2ztizUD1yDD9i2Slb8kevRCgEHrP9xKx+Hw8URMGNrGxjqZieBjiF1x4xLZZpF1REdjhO1tmQiNum/PQpJWWQMw/5iH+sSH/JDnH62TAH9hogVxrr+zHG6snIV4
ziW0tHDQsQaxjz1Z9Fclc9pSGOe4h/tI+6N2aaSS8tuUxEscwfn2/LTWgVUR45xASveoZzIV++2T8Ds3nMSES6sh6uctan0VhQE9o1kbg4o5zRdkWG1O5a7bhtK8nLIlTdqCvlc5Ywa+1uHc3xC7tPPHHlp+ACbIk+ocmjoZ40Y2Cqdo7IfmnFlNgr6FveBGZVVeQxl19OYpwoK+XR+q4VhXQf8nPwjocB3dfr/+hrrCkbnBlkJP8n3gzuOKJc22hf05kkakxESMyQEyLdMgzqs+Kq3QsqtRffmOrKl6t8/zm8wkk1vu43seGyj0W8lvuKwz4A7FApHrD7/8W32C8KpUx2H5YhMDF1CCJr/VfazDFleNq/PFkTz5HesloqumrbU583DkvlcUS/RqZE9tg+BlqD3mNCpgM0RtXZSkNr2S3R7OswltAfQX/rKxeYzWlxwt7aERnLzNthmgBJWkkHE565uT2fsuGFfUGjLw0CgeO2MNwAS/iYOl0cLRoN+MKrOVr+2O9bWSZRj9gTxWFRNchZE9ASSWJOQrYw3RIP+7ROOVZfN7UkgVo2ZxYSw2u4eeW3yhon3as8UrW3Fq/Y8iqfqJ5RXs2yfsj82cyTCRa+XTTke72qSB2iY7+cAnbsjbS6N3jVDMZMoOaXozRek+4o27tTYG0u7ERFvQO+ZNv/ztVdCkseMdBoCO9OcPOxJrYRdBF5Bdp/Wml582pTZ8QDczm9I1Fneiz9SGuZA39l5hZKVGREyy2vYjlgaiX/UBL7JT67HBRkBVQlhwV0NpkTVbWd1+xn/dgvAvqwrWZaF20ZrkXy0DAqD7HIrv/i1MbO3tgekRYwU7rln9nhaGgXw40+W+QD6JCpiNOvaFhpDTZ6/3bODivjfPV34xOqwdXdOfj1ARdubgF99EpOVCKciKJ8hbselSfSnMIIbgGA63fB/EsLtE9Ap8Npwn4mThEKxE0x7eEh6+WU6uGMJ9o8XLVpg8AubXX7Gx
zvG7IOVCVpecarSLsgduILVwQvhO0Ij+cfN3f2VTKp8fgmkcCBV3nXF5GdX9hl4xFTKU2vTIuhZRDY3IpqedEN7+D0DQ8uiddPSXtNxytVAwFc38hA3+lqMg5RYU1BtpFBVmy58VJ/sHiByhPi+VRMWBl2+r+dsZadsOvdTRxmMDNqr7mhbOCFs8vA2UK7bE/qRTvKOs19KcpViwuUv6oH7lq8uWHt1Sng5wv5iUuVF3bHRFV0uRhaa7bHHM5yntx1HU7pBqDF1AqfkcpipJsDlQjlNOCIVtBxb7gsTV8OIBlmQ3rWUc4JD+YoWgrfNCiFU+Mtwz+SMlSAw44w3ir4aUvpRKRtBKKKJjoxW0P1dkPTw70ONfjJzTNUBCIRuSOa1VMsAp5/SQsoVmfrRmv8MX6DVxOy8pry9sB29XUGua6ddAuXqkr2YUPTFPWOcAyygbtonO5kSeabhfVuU2uHh5f8NKUsEm+bBy2kZdtjG81NS4NUR8iDecpKA4OPRnBIUc0JwwhQRlUQJQY4sZjMKNlRNlhH1qNjtPWjvk6KLBEvnTA8fVQM8TFVzIKuw5cpT3oxvcfoMJBBY9vmLJqAZ1JsnzvTJZwFum85dSw0dpdQ5ybRq3+gZAt0fFWIhLcHzv0dcwQkWogl8i7hih8rE9I96tz+MF37tx6XWdBlwjjUPIA//rXZXBo3F8pII8tptoBi3Y88tePnZhaBkWXtkdLYwLpcuA91D8XHpLG0DT4jEaG9j72xpYq0g/d58uhX1AcrC44ndrq9H03TndjJbpN+VreAVCIP7hCihvVl1j9ga0/SFOGvr5OGzE31HduKvTxcnOBbYDR/KmZuoB62/372AJMrQ8rVJD6fCvzkIP1ugNzM04SYxt4oSXUs/KABCJfzm8HS5gp6KoCmEN9nl91fP9rGWU6MPI6UFtrROsqocN2RilrvkRLMU7rG4tLcem2oC2DkJc6LyHxrNlg4kAm0e6k0f1UNMpl66f
HuwDwlKCWk3syowvuTaEPXdSRaMXNao9otY2juYruRC1jrNEwMrShOwYgH04GJLnpP53V/algXduYUTpRpbWN93j47i/jOE1iobpOwuvJ0xW7oTu4GKq8wHYV1D2vO4FYDKNywXIJ5QFvJoxMOPPyW9fDnUWODawIxTKiicatop3GXA1eHMYXsvHzk6q1oKAAVqvY32khKAFn1gYDauCjX3G+lvHcALfkzkg9PFsB3DIkK1RDbojjMWc8olowsw5zM/I6hoi7Tyllv50kkEX9fzk5pBK6Zdf0BGjd/5IQOMzGKUGGVQD42eq3Ny/vJUWsjwQkwqkzXAHRyLL6IuStcvK8QEXdltyppfk6VOFkL9jN2tx59rWulXjgDtZ56dR8qgEBTrEwbdj21JxkeHDjH8HUocGb+LfDLfIBTzsDKtjeG77KgM+0tPnC+2UW5CWBuBWU6KyK1Y6aO0Hf4KJkfrCsqaJC8MxI/WAUhOYBPcbJ3TzArTaeeUesaiEGdUFtUv5O2gS3vQYWQaIlY0ye717IRfXuC/IXhIu7LCVRhHtG5nYkN5veoOdRjU1PhPaDe8rFMldqQMJsGFUk6MvtiGZgzp+lD7pgA2LcYzhOfWRn0CfTaV0/ppw3NFpvmUryG8vYYjSNPsoUFnbeBYCctZlh1OmrJl532okkZNG/ectiHb1fiYsBAq7WTupSSukUlC23MboV4Hlc5J7jgHRVqHbTObmLXZkxmDOp8GIJA2Ab3ee99ol/Ds93Gn94qbc6Ln0M8NpUK9fkxiF0rXhX05Y6HB4uxn9dc3Ta9N9QputHlSrwgOOJO+kmCJWiUFhqGQfibnP5QsvLVbjoiMoTz6Xnd2y2j6T9pojr/X0McwPa8kGUAVYF1hjsV9RHAWGBG6AJ+qr/K5r8OE3eqUTQvGOOya1YZaxoedxje2hsauC9g8LeBqCXGJTJfsZGkDCNpPCtDSxSbaq0QyRV2/+ynCAtc9Uekpqvlz7zp1A
Av3cz2rMH0uPh4/7nsr4rsa2Zw55ZCjQLVPQWmUFNolGWrB+OhrK/n/cNe5ET4Wcn48UBtoLACT0doLvXIibBbscsKKfc6Sa+qwvvrLsm+4COtKefvvpjHpqmC8I4z9KTByXtWz2hxMEdjpfOrbRqwb8CaYoNTHCIrCFE/M1CaWa6fm+KkCnylri0TgXVIKzHjV+b8umqBN6YqDUSLY9qRKE4NAT5GIJXIi9iuMWtZRUzhhEOWUA8mq0aguNKRsTfOIh9a6QTDBTW6+VXIOvG3ySDTGgbqdgUFoGx1D+JQE004dpeTDBRSRRzxfN4nhrr6nGTecJOZyVluLpG9BZo+7WT0i/rskdgewR1kcMa2LkuqNfNLxcFiZG8f7tIV6n/T/EYvN7RgV5R2mBO/HaIAUJbMwg3coRBCjqz/9ZOAd3UAx9ZrMyqA0OffLGARxJ5L+p1zH3d9A/h7tjp+RUhTUnjQ0xwCyqsZlfHiYL6JIbrXA1U03gePudpbwWOhkuJknUBX8jtZZT2Tht2SQ+BBEubRmiquXS9agz4Og+cQKul9Sv1yoIso3W62jg2WxBQpLMoJRZHlj5AwaW2PHa3o5HIHWLazZ5w2VMPaawcxohoC2c4NdImlr8e0pv43btMO9/rbFczVWcum1XixIegTidHExoYUhfCyJo0iZZzt4s4PBD+62pnm8JZoyXKZVVRcdc2QzyyFYn5JSv7C4ihJHLlc35hzDUWjsvFLOIyUBtFYojZbvtIsfvYWHB/HMV46Sq6Hyi8dsRMJjdMDxH/FBH3BUPBQniBv3BAe7N+7HKujgrjMPe5BScMqa0S7uU+FfpuGUJEha+1DaeAtDlPYN8a7mg47iynGEYNeivNN/FmRx0r4dheiqJVPPc272VM+R65gCS9cdXinqFyfuReGp99iTUq4hzmS6vne2nA1AD8TnjO9BFORJbRXpOhu9k3ACC5JXfAWuRX4u7/PCKv7y40gsLJvdcRlQvzOd9
auyhy2Ec8/z9NgvPZ60bNnkkr9Ng5HjzdORuzF9RJ943voLS2rBYl/wh2yLcccD9USqd9k9Noclo70y0G9hb7o5xTOVCGNdoi9+F65t0a1iZzRotmhExTAHbooB01dOOGajUQZ6kBaICxjEzscfpXModbcz0ODgrL+zaBfpWJfhieJEcYHizRSXPFRMI44qOOu3Cr9xzXrlhYyiXf0wYlKLc6L7ln6kP2ztrG/SxYaUz6C7CwiVs6GmPe1SHHQSz7qXstJrUZQVw7ZNl5FfA7ToGS0kYsBop3SE6BfuISg5npQjouonWkl4Hg29bz2Jg/LcYqfjhTAXb02v4wMEMmqwbtlTAE2tYUir6BOmVOHLjdN591dEN/gRaa+Oo8bquVhHoCXub3yyWCKkt2KHRzf4P2XK1TQJuVupZD8W5pjqvYY74bq0jLiCl4TmcG8B6QxdlAkZkfAh0hcXwdUVlX0YmMEcRBEP1d9hHZTa4XhwVTf8/5RrrxNFu4CBYoYpfsgq7JFf48Rt7e8NQoOLR3mhbPyAqkMcsx+45py+r2xiUP2JSO+eIg9U0ofd6qxUL+7bpYQsKzN3Qeza4Vo14EKEe1JYQ+rob4h8Za5HTIrW3VueJ5pJeygem/Tnvm0LwwmLlByUJEAv1WVrsQMB5GlAa3yKsN063dBlnAMaSTtyFgGC3UvM5XH2CpJoRG2fpjpQfXuaNwOAmFhPdjM7tFXe9jTRxLB6yLmYEmU0bfJ/cvw0lMDFrsm3YcT0y/WbMB6NIa7k7yr6E6qMm2CXJBKm36BDEzHzzGq8ybDEwooDLswJDAfBm5ipMt5mXKqhWVh/t/svA24e+tBsotcGzeNMaZj7egMBnSXclFsiW/mgIiwTW0GIVJx23eJAwGBjt9Gwho9y/R58NAt5ZnLGuo/iibbunWK7ian04aIej/eKdJvzvPA53q97n1+3pTqk1NRYGklw0dA3acJwBjOQy61DNrppab5QyZ6GegwKb
LBo56KxbLsI8fOjQFQjgr+VkJOShkdb63bSZ8bGr2bwWE/9DkOkCBL46lirnFZjchV+/sxX/vJ0GY8O7spVtEk6nCSsqVltsmyHB5/IZl47He5p28/VEOEOc67fCaNCQwATa4uIDOLeiSXLW4w8mD1vN+bFT4RkBPYw8jq8vwF0ceREwNUe2nl6wZnOO4nzbTBWBNaXjSgNrWOJ7Gj1KSr6qmhtt+3CEBOw/s6OzbK8aUWzkgIGP5x4Ms3YcK7zUlIw6Xgno2tBIoBywXUEkUxoN5daMnVg5hhyZesS7PCvnBTr2TMY1D2fN/sir0OIiN1XDPyC0oIUV3lKINCKB4N97oDxoVvCcOBUTN4R8wUbtBqXg288OWsuBnzH9GcbsJLym64ybBKwBznic2pYScLqMdKau+BjFtIU9aEb+zfrMFNVrmI+IS3dZHdEFP8AuDeOLJsTsptud5Ho95Rn7sBsFihrWdXLcmkeIyevYTu1NDt9P9D+NN8Gwr6vaTFrhTWMbZJxLVu68eXqonaEydcqsw/WCP9qxVs2fEXaZZ7WQcdQd4x7R+TxPN2WeTgdbhaSZR+e74z66TW9IxHm70YyhkgasBvj5ji8OHpbBaSSLQINSrjFX1npG5ZtaxElLkJaIbOOf9O2+lgEjoWLyrEXvulUS1CLm8JI6hLXSDYLNnMd9ZN0KAatDE5R0aM5iu3VjgzL8F2A+mrfVgA2TscIM+8rq8tRemcr46TLt/eRafUi6wzkpurHLiMLKISgV3M0R8TcHOlclqJ/nfbQvQ6SgqmD+K2AksfVuQmNz4QkHZItypFnBWNO4lBQauVaLl3us+P1NrPjzHC42LG2za7VtUxOH9R/tYSF6D8aD2/Gd0Q6VAFw7NNa2Sw1qP9Kpphs2eKWC/uFXD6AGKZ8Go6Rigpig0xdhoC0pzhVduMW5H7dzVM24i1a2CamUA6GKgNcai6ParOlrF1KjUORpzxICtmn3kKSGgcbQqqe0
k8dNFfzbr7cTsf9+meYhgBKfUaEgka7IyTSqHOzOyF8grn1pDPKCRnr4tVwKKCzm9F+1YbkE73IzJJ/0Lc+FKa88Sk5OmJ/het3ZoFe8bU+n08uqgdFThs8NVgTEYUPmEwILLEyXKBZO40jM9DxK1i3XOXfgjdL80Ao0WmeXHkC3K0wwe7yFrvJ/e3bcbOAUz7B2fGHClZWwr4oqGZuVFwW2Mzavy8Qki3v1WrgY7ZGblpTfa0LCab+XeVK4mpGNH5DSubznj94Um1SPpg/xxSuy5plLPY4ATj69n/3IJdptscrUhj9BHtm/HFfgrAEr60sG5OMfR0a1sO2q4mW2NIk4Z6yKfj22Ca8tcpROz1VnSB0I/TPcN+VNDJWHdFPsONfD0IFfUrpMlXer2PS+AZCB5k2SxD1xH/5uka4cPabXxwSiWPwObBejqmjBicXTRlzk+9QTZAa0kIX2/HVXd5v5+YdJm0i1Jew9x2XUwTHSWtWgaNJBYqKUiV8maItOP4JeK+jIMEXNS/MEYLVxU6uM4swciEUNJOtlkyabILngYmWOyXWcDp4ImFGFKGj3WFkD/58HVtWEANpXlc65D3/EU7dMsohL6uqroaUKWStC8YaWtoJ6ngCSd7oS2K6nyxxK2THMCj7KtDtm1OGJTYdhAo+Cgll4zekQRHhRFO71orijf/8uGGnDUhf8vlbcYzyFdBZ3xOoTGLblSdKTPRtmgBXxB4fBJG9gBSC1CoqoqUDY/JxxvqTZ4MAnBe6OP7gM6LBs++jm5SVkJ2UYWmqvWfjAb4ghBZBYmXc8io+VGGQIYv8Gpj7PvrzjASpg6X5VAAAAJV14+MgVxNgAAc45gJADAOYs4X+xxGf7AgAAAAAEWVo=
SOURCES
base64 -d exact-source.tar.xz.b64 > exact-source.tar.xz
printf '%s  %s\n' '31ea2d15f92fc28a52f66f81ee8bd07d294602f8859a137ff3340463524b9ee3' exact-source.tar.xz|sha256sum -c -
mkdir source
tar -xJf exact-source.tar.xz -C source
(cd source && sha256sum -c SHA256SUMS)
python3 - <<'PIN_LOAD'|tee original-four-and-pure8-immutable-parent-check.log
import os,pathlib,json,hashlib,urllib.request,base64,tarfile,io,re
H=lambda b:hashlib.sha256(b).hexdigest()
p=json.load(open('requested-source-pins.json'))
def get(commit,path):
 assert re.fullmatch(r'[0-9a-f]{40}',commit)
 with urllib.request.urlopen('https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+commit+'/'+path,timeout=100) as r:
  assert r.status==200
  s=r.read(2400000);assert len(s)<2400000
  return s
r=p['selected10_actual_load_only'];q=base64.b64decode(b''.join(get(os.environ['CAPSULE_COMMIT'],r['path']).split()),validate=True)
assert len(q)==r['bytes'] and H(q)==r['archive_sha256']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 n='ExactSelectedOriginalFourRosterDataDec29';rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
 assert len(rows)==21 and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
 assert 'ten_only_no_old_geometry; strict_generator; doCheck=true; exact_types; std3; independent_K' in z.extractfile(n+'.acceptance.log').read().decode()
 b=z.extractfile(n+'.olean').read();assert len(b)==r['raw_bytes'] and H(b)==r['raw_sha256'];pathlib.Path(n+'.olean').write_bytes(b)
 members={f:z.extractfile(f).read() for h,f in [row.split('  ',1)for row in rows]}
 pathlib.Path('selected-actual-parent-full-member-sha.json').write_text(json.dumps({f:H(data) for f,data in members.items()},indent=2)+'\n')
 print('ACCEPTED_ORIGINAL_SELECTED_TEN_LOAD_ONLY',n,len(b),H(b))
q=base64.b64decode(b''.join(get(p['pure8_git_commit'],p['pure8_path']).split()),validate=True);assert H(q)==p['pure8_archive_sha256'] and len(q)==154572
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile('SHA256SUMS').read().decode().splitlines();assert len(rows)==20
 assert all(H(z.extractfile(n).read())==h for h,n in [row.split('  ',1)for row in rows])
 n='H3OriginalRosterExactCanonicalAllOwnerWitnessEliminationDec29.olean';b=z.extractfile(n).read();assert H(b)==p['pure8_raw_sha256'];pathlib.Path(n).write_bytes(b);print('ACCEPTED_PURE8_LOAD_ONLY',n,len(b),H(b))
r=p['standard_table_exact_archive'];q=base64.b64decode(b''.join(get(r['commit'],p['retpath']+r['file']).split()),validate=True);assert H(q)==r['sha']
with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
 rows=z.extractfile(r['sums']).read().decode().splitlines();assert len(rows)==r['members']
 assert all(H(z.extractfile(n).read())==h for h,n in [row.split('  ',1)for row in rows])
 assert r['marker'] in z.extractfile(r['accept']).read().decode()
 n='complete-2601-proof-facets-pins.tsv';b=z.extractfile(n).read();assert H(b)==r['raw'][n];pathlib.Path(n).write_bytes(b);print('ORIGINAL_STANDARD_ONLY_FIXED_TABLE',H(b))
r=p['R2_actual_five_load_only']; rec=[]
for e in r['entries']:
 txt=get(r['commit'],e['path'])
 assert hashlib.sha1(b'blob '+str(len(txt)).encode()+b'\0'+txt).hexdigest()==e['git_blob']
 q=base64.b64decode(b''.join(txt.split()),validate=True)
 assert len(q)==e['bytes'] and H(q)==e['archive_sha256']
 with tarfile.open(fileobj=io.BytesIO(q),mode='r:xz') as z:
  n=e['module']; rows=z.extractfile(n+'.SHA256SUMS').read().decode().splitlines()
  assert len(rows)==e['member_count'] and all(H(z.extractfile(f).read())==h for h,f in [row.split('  ',1)for row in rows])
  sig=z.extractfile(n+'.acceptance.log').read().decode();assert 'std3; independent_K; no_cut' in sig
  ty=json.loads(z.extractfile(n+'.type-axioms.json').read())['verified_named_std3']
  assert len(ty)==e['type_count'] and all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in ty)
  b=z.extractfile(n+'.olean').read();assert len(b)==e['raw_bytes'] and H(b)==e['raw_sha256']
  pathlib.Path(n+'.olean').write_bytes(b);print('ACTUAL_R2_RESTORE_ONLY',n,len(b),H(b))
  rec.append(dict(module=n,member_sha_count=len(rows),raw_sha256=H(b),archive_sha256=H(q),type_count=len(ty)))
pathlib.Path('R2-actual-five-load-only-full-member-receipt.json').write_text(json.dumps(rec,indent=2)+'\n')

PIN_LOAD
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Ring Mathlib.Data.Fintype.Pi
 printf '%s  %s\n' 3621d016ef00906a9538347e3565bc44f5fe22210006ba64009b183c8ff6338f Mathlib/Data/Fintype/Pi.lean|sha256sum -c -
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP"
export H3_PINNED_FLEX_LITE_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH"
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
rows=pathlib.Path('complete-2601-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2601 and len({x.split('\t')[2]for x in rows})==2601
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')];total=0
for row in rows:
 h,size,n=row.split('\t');p=next((q/n for q in paths if (q/n).is_file()),None)
 assert p and p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(size)
assert total==569045864
print('actual exact 2601 proof facets',total)
oldnames={x.split('\t')[2] for x in rows}; newer={}
for q in paths:
 if not q.is_dir() or q==pathlib.Path(os.getcwd()) or 'lean-4.33.1-linux/lib/lean' in str(q):continue
 for file in q.rglob('*.olean*'):
  if not file.is_file() or file.name.endswith('.hash'):continue
  n=str(file.relative_to(q))
  if n in oldnames or n in newer:continue
  newer[n]=(hashlib.file_digest(file.open('rb'),'sha256').hexdigest(),file.stat().st_size)
assert 'Mathlib/Data/Fintype/Pi.olean' in newer
pathlib.Path('extra-Mathlib-Pi-proof-facet-pins.tsv').write_text(''.join(f'{h}\t{b}\t{n}\n' for n,(h,b) in sorted(newer.items())))
print('extra exact pinned Mathlib Pi proof facets',len(newer))

FCT
cat > audit-standard-named.py <<'AUDIT_STD'
import re,sys,json,pathlib
f=pathlib.Path(sys.argv[1]);s=f.read_text();expected=set(sys.argv[2:])
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(rows)==len(expected) and set(n for n,_ in rows)==expected,rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows)
assert 'sorryAx' not in s and 'error:' not in s
f.with_suffix('.json').write_text(json.dumps(dict(verified_named_std3=rows),indent=2)+'\n')
AUDIT_STD




cp source/*.lean .
run_stage () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 if ! /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" > "$T.strict.log" 2>&1;then tail -60 "$T.strict.log";echo "NEW_STAGE_STRICT_FAILED $T";return 1;fi
 if ! /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" > "$T.type-axioms.log" 2>&1;then tail -60 "$T.type-axioms.log";echo "NEW_STAGE_TYPE_FAILED $T";return 1;fi
 if ! python3 audit-standard-named.py "$T.type-axioms.log" "$@";then cat "$T.type-axioms.log";return 1;fi
 if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" > "$T.kernel.log" 2>&1;then tail -60 "$T.kernel.log";echo "NEW_STAGE_K_FAILED $T";return 1;fi
 grep -Fx "replaying $T" "$T.kernel.log" || return 1
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then return 1;fi
 cat "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics"
 printf 'FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=%s; exact_named_types=%s; std3; independent_K; no_cut\n' "$T" "$#"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log requested-source-pins.json original-four-and-pure8-immutable-parent-check.log selected-actual-parent-full-member-sha.json mathlib-raw-facet-check.log R2-actual-five-load-only-full-member-receipt.json extra-Mathlib-Pi-proof-facet-pins.tsv)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}


run_stage ActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29 H3-Four-Roster-ActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29-Strict-Type-Independent-K-Dec29R3.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.ready_at_same_owner_implies_any_mark_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_original_one_and_either_imply_same_original_any_mark_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.actual_original_ready_implies_zero_prefix_dec29 || true
if test -f ActualOriginalFourRosterNativeAnyDominanceAndZeroPrefixDec29.actual-K-accepted; then run_stage ActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29 H3-Four-Roster-ActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29-Strict-Type-Independent-K-Dec29R3.tar.xz RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.exact_original_key_hit_bool_iff_full_finite_key_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.exact_original_roster_hit_bool_iff_full_finite_hit_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.exact_original_roster_hit_bool_false_iff_not_full_finite_hit_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.exact_original_four_roster_nonhits_bool_iff_literal_native_guards_dec29 RectangularH3.Backwards107.ActualFourRosterCanonicalFiniteWitnessDec29.exact_original_native_forall_box_uses_unified_four_roster_bool_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29;fi
if test -f ActualOriginalFourRosterUnifiedFiniteBoolAndExactBoxGuardDec29.actual-K-accepted; then run_stage ActualFA13x13x48Rank113AllFourOriginalNonhitsDec29 H3-Four-Roster-ActualFA13x13x48Rank113AllFourOriginalNonhitsDec29-Strict-Type-Independent-K-Dec29R3.tar.xz RectangularH3.Backwards107.ActualFARank113OriginalFourNonhitsDec29.actual_FA_13_13_48_r113_unified_original_four_roster_bool_true_dec29 RectangularH3.Backwards107.ActualFARank113OriginalFourNonhitsDec29.actual_FA_13_13_48_r113_literal_original_four_nonhits_dec29 || true;else echo SKIP_DEPENDENT_NO_ACTUAL_K ActualFA13x13x48Rank113AllFourOriginalNonhitsDec29;fi
printf 'EXACT_FOUR_ROSTER_NATIVE_R3_NEW_ACTUAL_K_TOTAL ';find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l
