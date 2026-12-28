#!/usr/bin/env bash
# One source capsule: exact physical odd-three-head coefficient field, not an official H3 root.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-odd-head-core.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1; ML=0df444a360eaa60ab8c11dca51a86af692955474; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'capsule=%s commit=%s path=%s expected_script_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"
printf 'lean=%s mathlib=%s execution_scope=original_odd_head_projective_owner_only official_acceptance=none\n' "$LVER" "$ML"
awk '/^MemAvailable:/{good=1; if($2<7500000)bad=1} END{exit(!good||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<10000000)}'
cd "$W"
cat > transport.json <<'JSON'
{
  "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz",
  "archive_bytes": 501776,
  "archive_sha256": "ea087f6c6d7ba02a67993d029ef9f8e04f3348b93f513ea02f307d8333aff696",
  "format": "base64_parts",
  "parts": [
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part00.b64.txt",
      "bytes": 65552,
      "sha256": "d9eb9cf73329d49df6bade781fae3a82ec08ace2e088b89b58a88b0b992374f0",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part00.b64.txt",
      "commit": "1c73a0164075f1223de4c15e90223a2bd89606bf",
      "blob": "feb22a7c2ab89ecc32ee9c5180c10d4b642ae417"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part01.b64.txt",
      "bytes": 65552,
      "sha256": "5afa68c6df82ab659427709bfdc45754c5cb94edd7d76de3528796cd3d7bb842",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part01.b64.txt",
      "commit": "7c4ceb8a1f550e3d2581c29e6e5d6e0b1c9331fd",
      "blob": "0381ad68f54e473481dd5752c1bd6d7c821636aa"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part02.b64.txt",
      "bytes": 65552,
      "sha256": "d43b5071f328ba12c6de8c4c2c9a066949431353f560fcd867dd2b9c19a8055e",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part02.b64.txt",
      "commit": "31dd964e3ab3bcc3ce606881da7b723ea0ab437d",
      "blob": "7184f5c5f0113cbbeed5651579b56fe171a532d8"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part03.b64.txt",
      "bytes": 65552,
      "sha256": "de5cdf12550003a0ec4f35cf3b5b448dd18464b1386d965744ddb56d44f940b6",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part03.b64.txt",
      "commit": "25d9a22e54bc0b89d4a9b2991dda3e8d2e22deeb",
      "blob": "ed7e97ae592efd8e7bf30d6cbd0faa854c4c3d4a"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part04.b64.txt",
      "bytes": 65552,
      "sha256": "1a66b48c20caf1dee9e9f72f3c27ddcb7824884bed7a2efc6c315d4cecf72677",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part04.b64.txt",
      "commit": "967a5f99e06ed74444fd1cd40a27e62cac275b0a",
      "blob": "ffaa48f34631384d2c36a7cbb045fdf4cbccff93"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part05.b64.txt",
      "bytes": 65552,
      "sha256": "d6984c109425e310fed24175c33da0817f6d118f375340af40e234f2f679adf0",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part05.b64.txt",
      "commit": "a85dcc879d8347876aec64610cb76f34312e90a8",
      "blob": "10b2df5683033bb2455ad692dbaf7d5178be993f"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part06.b64.txt",
      "bytes": 65552,
      "sha256": "00a7f0dba31351d880549c0650b9b01c7a4f2d9c0496f58396b00d6adec28292",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part06.b64.txt",
      "commit": "2e9f1546ca6256b2b6b16c31601905352344b2ed",
      "blob": "f414ec0fc6340db89924bd825c4ecd62ed6187cf"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part07.b64.txt",
      "bytes": 65552,
      "sha256": "ea59dca7f4cb74df33be70e68768ab16d181504406983b6d05e2aaca3ffd3ffa",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part07.b64.txt",
      "commit": "04201ba91aa0c0a67628a03abd3fe39ec839c6ba",
      "blob": "34834f0f1fd1d35585e7db82abd40e11d287a202"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part08.b64.txt",
      "bytes": 65552,
      "sha256": "3586cefedb2ea297086328ed20f56455df0f6bbecb30ea73846c61b1cf824ef0",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part08.b64.txt",
      "commit": "b37234a807d722196671ca914fa42f48ab5d55b2",
      "blob": "9c7902207a398e6f95955c04be6f6936b8b1536d"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part09.b64.txt",
      "bytes": 65552,
      "sha256": "e14bc592c767d78912f7a210c3020c3d875b7aab10f3df3da026f08e9f5d9c8f",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part09.b64.txt",
      "commit": "119ee086e979416674915b7c8a921a3b44786d58",
      "blob": "c8d8be4d03e0e4ce5172c0b060576eab75158e45"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part10.b64.txt",
      "bytes": 13680,
      "sha256": "8fdcef849255b3b1968ea5ec806a9936ffc335cfaa8aa4f9f419fa74e8ad95b5",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part10.b64.txt",
      "commit": "9af7af878e6b948e6aefcc900754d8d7d5811f5c",
      "blob": "f478f51ffdb3f0c44f68296bc9a45439479ef3c8"
    }
  ],
  "audit_patches": [
    {
      "module": "U4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28",
      "filename": "AuditU4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28.lean",
      "old_sha256": "ab191820a711fdf9df278f210c3a952b8e1ed2dc6103cde48460aaacc0a25408",
      "new_sha256": "43f265b890b6af9da0dd577c261973a4c708a78ada6b75816a482d287b1a7e2c",
      "bytes": 3137,
      "alpha_renamed_proof_binders": [
        "hy",
        "hz",
        "nz",
        "ok",
        "sep",
        "bm",
        "cn",
        "owned"
      ],
      "source_sha256": "6707cd1d11d7ae0fd7609ef433fa85ec23cbdbef5a79f6e9309d451ff9e81dda",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/R2-AuditAlphaRename/AuditU4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28.lean",
      "commit": "590e0edc1adbb5705849bba68a5d9e812efb042b",
      "blob": "44f00c6595129604ce6f607b6c68b45013e1f33c",
      "sha256": "43f265b890b6af9da0dd577c261973a4c708a78ada6b75816a482d287b1a7e2c"
    },
    {
      "module": "U4OriginalActualThreeHeadFreeCellsGenerateTheWholeProjectivelyNormalizedOwnerFormDec28",
      "filename": "AuditU4OriginalActualThreeHeadFreeCellsGenerateTheWholeProjectivelyNormalizedOwnerFormDec28.lean",
      "old_sha256": "83dbba6dde151253b46c812081a78860710f0f4287f49d2dd5c2181a6029c4f5",
      "new_sha256": "7d2449d236f9e89ad29de9b2e8ada95183597e3f2894577694071b16e44703ad",
      "bytes": 1654,
      "alpha_renamed_proof_binders": [
        "sep",
        "sm",
        "qm",
        "ok",
        "free",
        "live",
        "bm",
        "cn"
      ],
      "source_sha256": "c5c235c20385b51bd6f859040cf8cf554d2d902b5bf93dcfe613231f5890321b",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/R2-AuditAlphaRename/AuditU4OriginalActualThreeHeadFreeCellsGenerateTheWholeProjectivelyNormalizedOwnerFormDec28.lean",
      "commit": "2ef5fe04838efc8de584480360c29f482d8be1f8",
      "blob": "5f0ce19178c54b99e8f578a9fcbf4000c5c73eca",
      "sha256": "7d2449d236f9e89ad29de9b2e8ada95183597e3f2894577694071b16e44703ad"
    },
    {
      "module": "U4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28",
      "filename": "AuditU4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28.lean",
      "old_sha256": "b3bdec9751242b55f775e6687755fc1144216f0d10033a3e16b58209fe1d2c25",
      "new_sha256": "08b1ca1fbe04f371a8b8d288ae85810e8d83e661f542e8c6f44199add85a2b2c",
      "bytes": 2473,
      "alpha_renamed_proof_binders": [
        "ind"
      ],
      "source_sha256": "04964ea5f2889ef65c92e24a12158ada143fadb6cbbe1934ef7dc5f6b8e09dc1",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/R2-AuditAlphaRename/AuditU4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28.lean",
      "commit": "0a0917cfc707cab71f72f5c59efc96b41fbc522a",
      "blob": "f5ed29dd2690f4a72ab8ce053037a4b98eaa4ff1",
      "sha256": "08b1ca1fbe04f371a8b8d288ae85810e8d83e661f542e8c6f44199add85a2b2c"
    },
    {
      "module": "U4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28",
      "filename": "AuditU4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28.lean",
      "old_sha256": "9b0e82b91f83bf6416810dffd0ffc31b8d8d77499bf17d0345b8c857b7e1ba7e",
      "new_sha256": "9abe8695f74b67ab8983847d851393d64ec99f61f82c84ce6bf6d945acf7fc61",
      "bytes": 1643,
      "alpha_renamed_proof_binders": [
        "xm",
        "ym",
        "zm",
        "nz",
        "sep",
        "hy",
        "hz",
        "bm",
        "cn",
        "live",
        "ok"
      ],
      "source_sha256": "27255bec91680d26f0084c0e1af4df41596aad1dc0b46d982963b86198647a44",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/R2-AuditAlphaRename/AuditU4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28.lean",
      "commit": "07632a68ecb729235465298997f8ccb596b26f3f",
      "blob": "bda5e1b1e94e4efb0e7e422ab7a4bf20d7b57221",
      "sha256": "9abe8695f74b67ab8983847d851393d64ec99f61f82c84ce6bf6d945acf7fc61"
    },
    {
      "module": "U4OneOriginalIndependentLongEdgeTableAndSameBaseFirstDirectionsPayTheActualThreeDimensionalProjectiveOwnerCountDec28",
      "filename": "AuditU4OneOriginalIndependentLongEdgeTableAndSameBaseFirstDirectionsPayTheActualThreeDimensionalProjectiveOwnerCountDec28.lean",
      "old_sha256": "ec9484fd56dce206780b70e00f0e97bb7bbe39510a1ebf0afe985d7d3d2e9e0c",
      "new_sha256": "0c67efffb33aa1aeb06bebe068ad429cd4292ef9ff852b9cdf5252182105f0aa",
      "bytes": 2352,
      "alpha_renamed_proof_binders": [
        "ind",
        "nz",
        "sep",
        "bt",
        "ct",
        "live",
        "owned"
      ],
      "source_sha256": "5e40b72c5e7a62bcbab0b41e443899c3f60a10089d764ab86c0cddbb4c410c21",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/R2-AuditAlphaRename/AuditU4OneOriginalIndependentLongEdgeTableAndSameBaseFirstDirectionsPayTheActualThreeDimensionalProjectiveOwnerCountDec28.lean",
      "commit": "46e98f2fe3bf3d0d4f49caa0f9318c865f66d60a",
      "blob": "932849db068ee017f84af15fca0a55a4c369188c",
      "sha256": "0c67efffb33aa1aeb06bebe068ad429cd4292ef9ff852b9cdf5252182105f0aa"
    }
  ],
  "prior_failed_job": 161568126486,
  "prior_actual_results": {
    "strict_passed": 3,
    "type_linter_errors": 26,
    "non_linter_errors": 0,
    "unstarted_due_to_parent_not_accepted": 2,
    "accepted": 0
  },
  "prior_accepted": [
    {
      "name": "H3-CI-Odd-Head-U4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28.tar.xz",
      "archive_sha256": "053879eee950c3e9d4bc44016c8e5c30746a22d20340b6c77c50f23f08fdcc33",
      "archive_bytes": 107440,
      "format": "base64_parts",
      "parts": [
        {
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161570729737-H3-CI-Odd-Head-U4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28.tar.xz.b64.txt",
          "commit": "708049842b5f09ab7cc80fbe54e77ececcffb1b2",
          "blob": "f8d70e519c74e057b624c812ebc89eea3a845f84",
          "bytes": 143257,
          "sha256": "befd08d2687e6d1cabdde0c558bed502cc0c0a8eb718e21d325926458e75b886"
        }
      ],
      "members": [
        {
          "name": "./U4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28.olean",
          "module": "U4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28",
          "sha256": "549ff08bc6837e0409e79e7a121630e7226d6ecd67f0ada98a7db3fb3bcc9d7a",
          "bytes": 406872
        }
      ],
      "original_return_job": 161570729737
    },
    {
      "name": "H3-CI-Odd-Head-U4OriginalActualThreeHeadFreeCellsGenerateTheWholeProjectivelyNormalizedOwnerFormDec28.tar.xz",
      "archive_sha256": "f99da2c97ba69d9a8ee7372a6c61df01f9055f529615ac2864a89b94ea6bfc1f",
      "archive_bytes": 125348,
      "format": "base64_parts",
      "parts": [
        {
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161570729737-H3-CI-Odd-Head-U4OriginalActualThreeHeadFreeCellsGenerateTheWholeProjectivelyNormalizedOwnerFormDec28.tar.xz.b64.txt",
          "commit": "a3ae526158231c5703939505995f8bd6378653b1",
          "blob": "18fe62ff279710efa242d8c4e34677289fa19c22",
          "bytes": 167133,
          "sha256": "5b3fd0540c476f3627a2225d12c68838a1226cc342c340c86488ca1db190e73f"
        }
      ],
      "members": [
        {
          "name": "./U4OriginalActualThreeHeadFreeCellsGenerateTheWholeProjectivelyNormalizedOwnerFormDec28.olean",
          "module": "U4OriginalActualThreeHeadFreeCellsGenerateTheWholeProjectivelyNormalizedOwnerFormDec28",
          "sha256": "8de05419800fb21e6d68dbb17b859679ed9f4d77da16773f5ef777b7a2bbb316",
          "bytes": 451264
        }
      ],
      "original_return_job": 161570729737
    },
    {
      "name": "H3-CI-Odd-Head-U4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28.tar.xz",
      "archive_sha256": "2df0a56328b7bc8311f6d048db4315ed292a13e38c6c38494e338b712da2bfef",
      "archive_bytes": 92768,
      "format": "base64_parts",
      "parts": [
        {
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161570729737-H3-CI-Odd-Head-U4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28.tar.xz.b64.txt",
          "commit": "57f32c64558df7ce05540b0166fc22aa06036190",
          "blob": "fc69188225f1224b4673521c11a73a78babf08be",
          "bytes": 123693,
          "sha256": "dffa5155feaae035db7cf649defd27db16e409a094c0f45394bec27c25ba93b7"
        }
      ],
      "members": [
        {
          "name": "./U4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28.olean",
          "module": "U4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28",
          "sha256": "b8c10b61fa95ff4549a40cccebb7e60de45f201c85052b9ac188b61c165fd948",
          "bytes": 341296
        }
      ],
      "original_return_job": 161570729737
    },
    {
      "name": "H3-CI-Odd-Head-U4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28.tar.xz",
      "archive_sha256": "44fa27fcfd69a96daf1e551bffa8f89de3b97d9e872486bbc8be37c6ce9d3e24",
      "archive_bytes": 58032,
      "format": "base64_parts",
      "parts": [
        {
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161570729737-H3-CI-Odd-Head-U4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28.tar.xz.b64.txt",
          "commit": "e5adade0e6417fb129e5600f576905ba042359e3",
          "blob": "3ecca59d414d74db6a94388ec26c2bc7385da389",
          "bytes": 77377,
          "sha256": "7bd9ca566e699637976eb023fcb4292d4d41987ae69a1376bfe94797037eb179"
        }
      ],
      "members": [
        {
          "name": "./U4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28.olean",
          "module": "U4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28",
          "sha256": "582c3adf2d6a588f18e3c6d5bc79db3e1bfc0447d0a6730465e5854791f726c7",
          "bytes": 199544
        }
      ],
      "original_return_job": 161570729737
    }
  ],
  "selected_module": "U4OneOriginalIndependentLongEdgeTableAndSameBaseFirstDirectionsPayTheActualThreeDimensionalProjectiveOwnerCountDec28",
  "source_patch": {
    "module": "U4OneOriginalIndependentLongEdgeTableAndSameBaseFirstDirectionsPayTheActualThreeDimensionalProjectiveOwnerCountDec28",
    "filename": "U4OneOriginalIndependentLongEdgeTableAndSameBaseFirstDirectionsPayTheActualThreeDimensionalProjectiveOwnerCountDec28.lean",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/R5-OnlyFailedLiteralTable/U4OneOriginalIndependentLongEdgeTableAndSameBaseFirstDirectionsPayTheActualThreeDimensionalProjectiveOwnerCountDec28.lean",
    "commit": "43e9bbcf40aeb4e4c2da4d958bb09bb9d8b78a13",
    "blob": "af99364884941f06c1a47b611ce7deacdf8577e3",
    "bytes": 6925,
    "sha256": "36e4fdd6d9e7afa03808795020e927b0b82022ac4c891e468613a1f7a83c8cee",
    "old_source_sha256": "5e40b72c5e7a62bcbab0b41e443899c3f60a10089d764ab86c0cddbb4c410c21",
    "prior_failed_job": 161577497801
  }
}
JSON
# Only public immutable Git bytes are requested; no authentication, cache push or repository write.
python3 - <<'PY'
import base64,hashlib,io,json,re,tarfile,urllib.request,urllib.parse,time
from pathlib import Path as P
root=P.cwd();transport=json.loads((root/'transport.json').read_text());C=root/'capsule';C.mkdir();A=root/'accepted';A.mkdir()
def sha(b):return hashlib.sha256(b).hexdigest()
def fetch(q):
 assert re.fullmatch(r'[0-9a-f]{40}',q['commit']) and not q['path'].startswith('/') and '..' not in P(q['path']).parts
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+q['commit']+'/'+urllib.parse.quote(q['path'],safe='/')
 for attempt in range(3):
  try:
   with urllib.request.urlopen(url,timeout=60) as res:b=res.read(q['bytes']+1)
   assert len(b)==q['bytes'] and sha(b)==q['sha256'],q['path']
   assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==q['blob'],q['path']
   return b
  except Exception:
   if attempt==2:raise
   time.sleep(2)
def decode(a):
 b=b''.join(fetch(q) for q in a['parts'])
 if a['format']=='base64_parts':b=base64.b64decode(b)
 elif a['format']!='binary':raise ValueError('unknown format')
 assert len(b)==a['archive_bytes'] and sha(b)==a['archive_sha256'],a.get('name')
 return b
z=decode(transport)
with tarfile.open(fileobj=io.BytesIO(z),mode='r:xz') as tr:
 for m in tr.getmembers():
  assert (not m.issym() and not m.islnk() and (m.isdir() or m.isfile()) and not m.name.startswith('/') and '..' not in P(m.name).parts),m.name
  assert P(m.name).parts[0] in ('source','meta','SHA256SUMS'),m.name
 tr.extractall(C,filter='data')
manifest=json.loads((C/'meta/manifest.json').read_text());assert manifest['lean']=='4.33.1' and manifest['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
for a in manifest['archives']:
 b=decode(a)
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as tr:
  for m in a['members']:
   raw=tr.extractfile(m['name']).read();assert len(raw)==m['bytes'] and sha(raw)==m['sha256'],m['module']
   assert re.fullmatch(r'[A-Za-z0-9_]+',m['module'])
   (A/(m['module']+'.olean')).open('xb').write(raw)
 print('accepted_original_archive',a['name'],a['archive_sha256'],len(a['members']))
assert len(list(A.glob('*.olean')))==14
print('all_accepted_original_nonstandard_raws_exact=14')
assert len(transport['prior_accepted'])==4
for arc in transport['prior_accepted']:
 b=decode(arc)
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as tr:
  for p in arc['members']:
   m=p['module'];raw=tr.extractfile(p['name']).read();assert len(raw)==p['bytes'] and sha(raw)==p['sha256']
   receipt=json.loads(tr.extractfile('./'+m+'.acceptance.json').read())
   assert receipt['object_sha256']==p['sha256'] and receipt['runner']=='52247443480'
   assert receipt['script_sha256']=='bab7b1b72603db3499c696fde8143e823bdaa4e03f162ad500662d24e51d15a5'
   assert receipt['standard_closure_sha256']==manifest['standard_closure_sha256']
   q=next(x for x in manifest['new_modules'] if x['module']==m)
   assert receipt['source_sha256']==q['source_sha256']
   for f,info in receipt['files'].items():
    bb=tr.extractfile('./'+f).read();assert len(bb)==info['bytes'] and sha(bb)==info['sha256'],f
   for phase in ('strict','type','original-axioms','K'):
    assert 'exit=0' in tr.extractfile('./'+m+'.'+phase+'.metrics').read().decode()
   assert 'replaying '+m in tr.extractfile('./'+m+'.K.log').read().decode()
   assert all(not(set(x[1].replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for x in receipt['original_axioms'])
   (A/(m+'.olean')).open('xb').write(raw)
   print('accepted_R2_return_parent_reused_not_recompiled',m,p['sha256'])
assert len(list(A.glob('*.olean')))==18

patched=root/'audit-R2';patched.mkdir()
assert len(transport['audit_patches'])==5
for q in transport['audit_patches']:
 old=(C/'source'/q['filename']).read_bytes();assert sha(old)==q['old_sha256']
 org=C/'source'/(q['module']+'.lean');assert sha(org.read_bytes())==q['source_sha256']
 new=fetch(q)
 names=q['alpha_renamed_proof_binders'];assert all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',n) for n in names)
 pat=r'(?<![\w.])('+'|'.join(names)+r')(?![\w.])'
 expected=re.sub(pat,lambda m:'_'+m.group(0),old.decode()).encode()
 assert new==expected and sha(new)==q['new_sha256']
 undo=r'(?<![\w.])_('+'|'.join(names)+r')(?![\w.])'
 assert re.sub(undo,lambda m:m.group(1),new.decode()).encode()==old
 (patched/q['filename']).open('xb').write(new)
 print('type_audit_R2_alpha_equivalent_byte_undo_exact',q['module'],q['new_sha256'])
sp=transport['source_patch'];old=(C/'source'/sp['filename']).read_bytes();assert sha(old)==sp['old_source_sha256']
new=fetch(sp)
head=lambda b:re.findall(r'^theorem\s+\w+\s*\n.*?\s*:=\s*by',b.decode(),re.M|re.S)
assert len(head(old))==2 and head(new)==head(old)
dest=root/'source-R5';dest.mkdir();(dest/sp['filename']).open('xb').write(new)
print('literal_E_R5_actual_theorem_headers_byte_identical',sp['module'],sp['sha256'])


PY
(cd capsule && sha256sum -c SHA256SUMS)
metric() { local phase=$1;shift; printf 'phase=%s\n' "$phase"; /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' "$@"; }
metric lean_download timeout 300 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 280 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG"|sha256sum -c -
metric lean_unpack timeout 180 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH" LEAN_NUM_THREADS=1
lean --version | tee lean.version; grep -F "version $LVER," lean.version; command -v leanchecker
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
metric mathlib_fetch timeout 200 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
mapfile -t CACHE_MODULES < <(python3 -c 'import json; print("\n".join(json.load(open("capsule/meta/manifest.json"))["mathlib_frontier"]))')
(cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -
 metric mathlib_public_read_cache timeout 900 lake exe cache get "${CACHE_MODULES[@]}"
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP"
export LEAN_PATH="$LP" RUNTIME_LIB="$W/lean-$LVER-linux/lib/lean"
# Fixed source-closure SHA and every actual standard .olean/private/server are verified.
python3 - <<'PY'
import csv,gzip,hashlib,json,os,re
from pathlib import Path as P
root=P.cwd();c=root/'capsule/meta/standard-closure.tsv.gz';meta=json.loads((root/'capsule/meta/manifest.json').read_text())
assert hashlib.file_digest(c.open('rb'),'sha256').hexdigest()==meta['standard_closure_sha256']
paths=[P(x) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x]+[P(os.environ['RUNTIME_LIB'])]
with gzip.open(c,'rt',newline='') as f:rows=list(csv.DictReader(f,delimiter='\t'))
assert len(rows)==meta['standard_variants']==10158
for q in rows:
 m,ext=q['module'],q['object_suffix'];assert re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',m);assert ext in ('.olean','.olean.private','.olean.server')
 rel=P(m.replace('.','/'));b=next((p/(str(rel)+'.olean') for p in paths if (p/(str(rel)+'.olean')).is_file()),None)
 assert b is not None,m
 f=b.with_name(rel.name+ext);assert f.is_file() and f.stat().st_size==int(q['bytes']),str(f)
 assert hashlib.file_digest(f.open('rb'),'sha256').hexdigest()==q['sha256'],str(f)
print('pinned_standard_variants_verified',len(rows))
PY
mkdir newproof
export LEAN_PATH="$W/newproof:$W/accepted:$LP" LEAN_KERNEL_PATH="$W/newproof:$W/accepted:$LP"
cp capsule/source/*.lean newproof/
# Only the disposable working audit files receive fixed public R2 copies; original capsule files remain untouched.
cp audit-R2/*.lean newproof/
cp source-R5/*.lean newproof/
df -k "$W";grep -E '^Mem(Total|Available):' /proc/meminfo
mapfile -t MODULES < <(python3 -c 'import json; print(json.load(open("transport.json"))["selected_module"])')
cd newproof
declare -A VERIFIED_NEW=()
while IFS= read -r prev; do VERIFIED_NEW[$prev]=1;done < <(python3 -c 'import json; print("\n".join(x["module"] for a in json.load(open("../transport.json"))["prior_accepted"] for x in a["members"]))')
accepted_count=0
for m in "${MODULES[@]}"; do
 [[ "$m" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]]
 test ! -e "$m.olean"
 missing=0
 while IFS= read -r parent; do
   if [ "${VERIFIED_NEW[$parent]:-0}" != 1 ]; then printf 'H3_CI_NEW_LOCAL_SKIP %s exact_new_parent_not_accepted=%s\n' "$m" "$parent";missing=1;fi
 done < <(python3 - "$m" <<'PYDEPS'
import sys,re,json
from pathlib import Path as P
m=sys.argv[1];meta=json.loads(P('../capsule/meta/manifest.json').read_text());names={x['module'] for x in meta['new_modules']}
for n in re.findall(r'^import (\S+)',P(m+'.lean').read_text(),re.M):
 if n in names:print(n)
PYDEPS
)
 if [ "$missing" = 1 ]; then continue; fi
 printf 'new_module=%s\n' "$m"
 awk '/^MemAvailable:/{seen=1; if($2<7500000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
 if /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" 2>&1 | tee "$m.strict.log"; then :; else rc=$?; printf 'H3_CI_NEW_LOCAL_FAIL %s phase=strict exit=%s\n' "$m" "$rc"; sha256sum "$m.strict.log"; continue; fi
 if /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.type.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "Audit$m.lean" 2>&1 | tee "$m.type.log"; then :; else rc=$?; printf 'H3_CI_NEW_LOCAL_FAIL %s phase=type exit=%s\n' "$m" "$rc"; sha256sum "$m.type.log"; continue; fi
 python3 - "$m" <<'PY'
import json,re,hashlib,sys
from pathlib import Path as P
m=sys.argv[1];meta=json.loads(P('../capsule/meta/manifest.json').read_text());q=next(x for x in meta['new_modules'] if x['module']==m)
sha=lambda f:hashlib.file_digest(P(f).open('rb'),'sha256').hexdigest()
patch=next(x for x in json.loads(P('../transport.json').read_text())['audit_patches'] if x['module']==m)
assert patch['old_sha256']==q['audit_sha256'] and patch['source_sha256']==q['source_sha256']
sp=json.loads(P('../transport.json').read_text())['source_patch'];assert sp['old_source_sha256']==q['source_sha256'] and sp['module']==m
assert sha(m+'.lean')==sp['sha256'] and sha('Audit'+m+'.lean')==patch['new_sha256']
out=P(m+'.type.log').read_text();rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(x for x,_ in rows)==sorted(q['audit_theorems']),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for _,a in rows),rows
assert 'sorryAx' not in out
# Verify actual original theorem declarations in addition to the exact typed aliases.
P('OriginalAxioms'+m+'.lean').write_text('import '+m+'\n'+'\n'.join('#print axioms '+x for x in q['original_theorems'])+'\n')
PY
 if /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.original-axioms.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "OriginalAxioms$m.lean" 2>&1 | tee "$m.original-axioms.log"; then :; else rc=$?; printf 'H3_CI_NEW_LOCAL_FAIL %s phase=original-axioms exit=%s\n' "$m" "$rc"; sha256sum "$m.original-axioms.log"; continue; fi
 if /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.K.metrics" timeout 180 leanchecker -v "$m" 2>&1 | tee "$m.K.log"; then :; else rc=$?; printf 'H3_CI_NEW_LOCAL_FAIL %s phase=K exit=%s\n' "$m" "$rc"; sha256sum "$m.K.log"; continue; fi
 python3 - "$m" <<'PY'
import json,re,hashlib,sys,os
from pathlib import Path as P
m=sys.argv[1];meta=json.loads(P('../capsule/meta/manifest.json').read_text());q=next(x for x in meta['new_modules'] if x['module']==m)
out=P(m+'.original-axioms.log').read_text();rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(x for x,_ in rows)==sorted(q['original_theorems']),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for _,a in rows),rows
assert 'sorryAx' not in out
assert 'replaying '+m in P(m+'.K.log').read_text()
sha=lambda f:hashlib.file_digest(P(f).open('rb'),'sha256').hexdigest()
files=[m+'.olean',m+'.lean','Audit'+m+'.lean','OriginalAxioms'+m+'.lean']+[m+'.'+x for x in ['strict.log','strict.metrics','type.log','type.metrics','original-axioms.log','original-axioms.metrics','K.log','K.metrics']]
patch=next(x for x in json.loads(P('../transport.json').read_text())['audit_patches'] if x['module']==m)
sp=json.loads(P('../transport.json').read_text())['source_patch'];prior=json.loads(P('../transport.json').read_text())['prior_accepted']
rep=dict(prior_R1_job=161568126486,prior_R2_failed_literal_job=161570729737,original_theorem_headers_identical=True,original_R2_source_sha256=sp['old_source_sha256'],old_audit_sha256=patch['old_sha256'],selected_R2_audit_sha256=patch['new_sha256'],audit_alpha_renamed_only=patch['alpha_renamed_proof_binders'],scope='new_local_physical_head_source_not_official_root',conditional_acceptance='strict exact_type original_axioms independent_K all accepted on this public runner; remote reader must read back/check artifact',module=m,source_sha256=sp['sha256'],old_parents=[(x['module'],x['sha256']) for a in meta['archives'] for x in a['members']],earlier_new_objects={x['module']:sha('../accepted/'+x['module']+'.olean') for a in prior for x in a['members']},original_type_audits=q['audit_theorems'],original_axioms=[(n,a) for n,a in rows],object_sha256=sha(m+'.olean'),standard_closure_sha256=meta['standard_closure_sha256'],runner=os.environ.get('GITHUB_RUN_ID',''),capsule=os.environ['CAPSULE_ID'],script_sha256=os.environ['CAPSULE_SHA'],files={f:{'sha256':sha(f),'bytes':P(f).stat().st_size} for f in files})
P(m+'.acceptance.json').write_text(json.dumps(rep,indent=2)+'\n')
PY
 unit="$W/out-$m";mkdir "$unit"
 cp "$m.olean" "$m.lean" "Audit$m.lean" "OriginalAxioms$m.lean" "$m".*.log "$m".*.metrics "$m.acceptance.json" "$W/lean.version" "$unit/"
 (cd "$unit" && find . -type f -not -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS)
 filename="H3-CI-Odd-Head-${m}.tar.xz";tar -cJf "$W/$filename" -C "$unit" .
 bytes=$(stat -c %s "$W/$filename");sha=$(sha256sum "$W/$filename"|cut -d' ' -f1)
 if [ "$bytes" -gt 1048576 ]; then printf 'H3_ARTIFACT_OVERSIZE %s %s %s\n' "$filename" "$bytes" "$sha"
 else printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$filename" "$bytes" "$sha"
      base64 -w3000 "$W/$filename"|sed 's/^/H3_ARTIFACT_CHUNK /'
      printf 'H3_ARTIFACT_END %s\n' "$sha"
 fi
 VERIFIED_NEW[$m]=1
 accepted_count=$((accepted_count+1))
 printf 'H3_CI_NEW_LOCAL_ACCEPTED %s %s official_root_unchanged\n' "$m" "$(sha256sum "$m.olean"|cut -d' ' -f1)"
done
printf 'H3_CI_ODD_HEAD_LITERAL_TABLE_R5_ACCEPTED=%s; official_acceptance=none\n' "$accepted_count"
test "$accepted_count" = 1
