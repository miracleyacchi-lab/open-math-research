#!/usr/bin/env bash
# One source capsule: exact physical odd-three-head coefficient field, not an official H3 root.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-odd-head-core.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1; ML=0df444a360eaa60ab8c11dca51a86af692955474; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'capsule=%s commit=%s path=%s expected_script_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"
printf 'lean=%s mathlib=%s execution_scope=actual_odd_three_head_all_centre_projection_and_eq17_eq18 official_acceptance=none\n' "$LVER" "$ML"
awk '/^MemAvailable:/{good=1; if($2<7500000)bad=1} END{exit(!good||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<10000000)}'
cd "$W"
cat > transport.json <<'JSON'
{
  "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz",
  "archive_bytes": 522552,
  "archive_sha256": "1c95193091c93602e526b35fc0da0692c8e451029a50a8f60f580a368c1e3060",
  "format": "base64_parts",
  "parts": [
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part00.b64.txt",
      "bytes": 65537,
      "sha256": "51f42e7fa1ad05b9e4972b3350ee5fc9d3c378404545146b0256291d6c748b48",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part00.b64.txt",
      "commit": "45dd029aa728390170e3b2bc62d5c081f7d034d4",
      "blob": "9446fa081b602cd2dda525a05d55bb7adc367efb"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part01.b64.txt",
      "bytes": 65537,
      "sha256": "3675c851f08294e3a98c7cadf4cfb001f62fb73df653814c7b1079d360d39a89",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part01.b64.txt",
      "commit": "76761d6fd43f3029d4df3e9d569c0108ffb06575",
      "blob": "b9b022e9a4972320c2c2b066872093fab82dee34"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part02.b64.txt",
      "bytes": 65537,
      "sha256": "c5e3f735db8e0b3877c99393bebc9e915da19621ebd54dd507c45cdab880c40c",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part02.b64.txt",
      "commit": "aa19acf6e0d2cf1c11e41495342696a517019eb4",
      "blob": "d0ae2a8e3ba6b669811ba8f1d2e942af28e60e02"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part03.b64.txt",
      "bytes": 65537,
      "sha256": "f1093b11108f628415a5cf5960cf8e2dce6626429a1f8da812ce5d3e915ac0d9",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part03.b64.txt",
      "commit": "71fe716662a57af375c64a28874add6585682c2f",
      "blob": "b101a0f7b4f52309065b720383b4fa01e8d9a568"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part04.b64.txt",
      "bytes": 65537,
      "sha256": "3834f34a093113bac2c8322d8ec6fcbf8912359e20ff529226d26cfaee07dfed",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part04.b64.txt",
      "commit": "b20b0b88378f0f76ca03f4bb8b6bbe307d16b86f",
      "blob": "f6451d6bcb7397ac22fb79449ea650b1ce05da93"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part05.b64.txt",
      "bytes": 65537,
      "sha256": "696036d02d088ef4b0b14bb4b433ddf9ac8cd4b67871ce3bf8fd30ecd0221db6",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part05.b64.txt",
      "commit": "491c2b690a212b1a36fadc6041d3b34a89ea2568",
      "blob": "11515e557025f0d4acfc74a915a10a0a5967452d"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part06.b64.txt",
      "bytes": 65537,
      "sha256": "0dd8fa135922a091d739e6ba116be9a6729ec39b91eeef8db7f4ae7f083b8fa2",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part06.b64.txt",
      "commit": "eb2e086a151c7ef666ea469d2ca111ed8b6fa3fd",
      "blob": "1bded58d7d2e3cb20fc916b896f17b8ed1534419"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part07.b64.txt",
      "bytes": 65537,
      "sha256": "1a6f85ac3bc022e870f4aad661973cafcfd582033424496e742bd56efc3f6bcf",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part07.b64.txt",
      "commit": "54a72bddea60fad56df67402dfe823ceb42f0859",
      "blob": "26a07135d9fe329e0bf2fb811fa047ca02270294"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part08.b64.txt",
      "bytes": 65537,
      "sha256": "13b2cb744a597615854d28c1015b0b10d6d51bc9a18d0341680c145715d8a425",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part08.b64.txt",
      "commit": "715c661de1ab4286ddbc8571e4aef8a73ccbfc99",
      "blob": "2174f91d83383c74b7605edb1d54295fceebc4bc"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part09.b64.txt",
      "bytes": 65537,
      "sha256": "8e1ea901edb02ee39aa23e0bc2b342e911f080d1f460aca4556eeea49d6fbfd0",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part09.b64.txt",
      "commit": "0e2ce226b7a26a4d04393e739d8806652ee05178",
      "blob": "90e82882e18d9b525b76d8270251126e3d62e6b1"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part10.b64.txt",
      "bytes": 41377,
      "sha256": "2c98fba61821686762081e81974d6c23e6ffcdfe82f31c842f8fd39184be75b5",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part10.b64.txt",
      "commit": "ed0971abe8355036a453b6d2bcbabe37aaa38051",
      "blob": "bf396c6f75377c927a96864be6b310a8e246629d"
    }
  ],
  "source_patches": [
    {
      "module": "U4EveryActualNonzeroThreeHeadCentreWithTheSameSelectedOriginalDirectionsIsExcludedByRealSeventeenAndEighteenOnOnePairTableDec28",
      "filename": "U4EveryActualNonzeroThreeHeadCentreWithTheSameSelectedOriginalDirectionsIsExcludedByRealSeventeenAndEighteenOnOnePairTableDec28.lean",
      "old_source_sha256": "379dafa71729da4ef876824256a10eff7e5cf0af381f7e98e6ea9d5fc563683e",
      "sha256": "a5fa3b064f3a1891c1890253a4cad3b5f587d0ac0d908551132c6b3be0976c85",
      "bytes": 11332,
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/R8-OnlyActualFinalCentre/U4EveryActualNonzeroThreeHeadCentreWithTheSameSelectedOriginalDirectionsIsExcludedByRealSeventeenAndEighteenOnOnePairTableDec28.lean",
      "commit": "10a1799afe01d1c632fbf2ec9602d980f0a63db0",
      "blob": "37286e098e3de0b8099748bfe034b0ec22e9b8d3"
    }
  ],
  "prior_accepted": [
    {
      "name": "H3-CI-Odd-Head-U4TheActualProjectedTwoHeadWithArbitraryDistinctSlopesPaysItsOwnExactSingletonFreeCellsAndNoOtherCoordinatesDec28.tar.xz",
      "archive_bytes": 131508,
      "archive_sha256": "b0d63c959f941a25a956f0c27573abecd4d1857c71b46aaff5914149e79c96ec",
      "format": "base64_parts",
      "parts": [
        {
          "commit": "f7a934ce4b0dbb4347019475040f7db62ef8fc66",
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161582994049-H3-CI-Odd-Head-U4TheActualProjectedTwoHeadWithArbitraryDistinctSlopesPaysItsOwnExactSingletonFreeCellsAndNoOtherCoordinatesDec28.tar.xz.b64.txt",
          "sha256": "82183a8aafe2f45a17dfb2a059b41983e668356da1e2f7eed823cf7597cd5319",
          "bytes": 175345,
          "blob": "e964b940c286278be65aafa744dc03d7cc93a5d5"
        }
      ],
      "members": [
        {
          "name": "./U4TheActualProjectedTwoHeadWithArbitraryDistinctSlopesPaysItsOwnExactSingletonFreeCellsAndNoOtherCoordinatesDec28.olean",
          "module": "U4TheActualProjectedTwoHeadWithArbitraryDistinctSlopesPaysItsOwnExactSingletonFreeCellsAndNoOtherCoordinatesDec28",
          "sha256": "d773d5aad95d4b13b9e801f06788002fde5c4428771efd9f38872d23dc18913f",
          "bytes": 476752,
          "accepted_source_sha256": "c88b5dc82a77d8900ee261a429f24d0e2feed9614294063433c60f78c719d008",
          "original_source_sha256": "c88b5dc82a77d8900ee261a429f24d0e2feed9614294063433c60f78c719d008"
        }
      ],
      "return_job": 161582994049,
      "run": "52251299793",
      "script_sha256": "120dc68bb1fe1e745a71be29d15c11275b3709f9e661391f751bf15e971e382a"
    },
    {
      "name": "H3-CI-Odd-Head-U4OneActualNonzeroThreeHeadCentreSpendsExactlyAtMostTwoRatiosAndFactorsTheSamePhysicalContractionsDec28.tar.xz",
      "archive_bytes": 113136,
      "archive_sha256": "3a66e221faf19f661a392a40756c0d2fbc5df91bdf0d19d19eda8edf02ac8bd6",
      "format": "base64_parts",
      "parts": [
        {
          "commit": "0337910952768c1a70f103a4045c07d79d395cfe",
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586166721-H3-CI-Odd-Head-U4OneActualNonzeroThreeHeadCentreSpendsExactlyAtMostTwoRatiosAndFactorsTheSamePhysicalContractionsDec28.tar.xz.b64.txt",
          "bytes": 150849,
          "sha256": "13e151be70bc26c1cc6789283046ab8b1a5456f7d3339aaa5019e8f989489c65",
          "blob": "d158dc122087ff73a50e05eef253f401236a90c9"
        }
      ],
      "members": [
        {
          "name": "./U4OneActualNonzeroThreeHeadCentreSpendsExactlyAtMostTwoRatiosAndFactorsTheSamePhysicalContractionsDec28.olean",
          "module": "U4OneActualNonzeroThreeHeadCentreSpendsExactlyAtMostTwoRatiosAndFactorsTheSamePhysicalContractionsDec28",
          "sha256": "d38f1e97fed78c0d4fd6ed833fe54f44a370ff808663bb33dcdeda1ad45ef930",
          "bytes": 412352,
          "accepted_source_sha256": "400b5c15b4f67fb9f53126790efe600e7e3619eb84764daa365e1b9c9d6a7e81",
          "original_source_sha256": "82d8c40608b0ee0eb15497f9090363f382ac07a1bf09f6fbb0d9716cc5c3a9a8"
        }
      ],
      "return_job": 161586166721,
      "run": "52252274238",
      "script_sha256": "fc1c7118a89e954a8d204ce20dfeec41cbde819c91807ff266876bcb71347b9d"
    },
    {
      "name": "H3-CI-Odd-Head-U4TheOriginalTwoProjectedPencilSlicesReturnFromTheirActualArbitrarySlopeFreeCellsToTheSamePhysicalAxesDec28.tar.xz",
      "archive_bytes": 107748,
      "archive_sha256": "2372a2d14eed7a8ea61e2bcd4a245f9612225029e4680993ce3424aba2d0a6b3",
      "format": "base64_parts",
      "parts": [
        {
          "commit": "3b05534a1ff4f4f5f027cca14fe8fa400851d77a",
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586166721-H3-CI-Odd-Head-U4TheOriginalTwoProjectedPencilSlicesReturnFromTheirActualArbitrarySlopeFreeCellsToTheSamePhysicalAxesDec28.tar.xz.b64.txt",
          "bytes": 143665,
          "sha256": "0a2d71ec876b721d51342fd613157213689264422154f1f647112dd03bf1ac5a",
          "blob": "efc224b9658f8e713e506f141eaad475690090c0"
        }
      ],
      "members": [
        {
          "name": "./U4TheOriginalTwoProjectedPencilSlicesReturnFromTheirActualArbitrarySlopeFreeCellsToTheSamePhysicalAxesDec28.olean",
          "module": "U4TheOriginalTwoProjectedPencilSlicesReturnFromTheirActualArbitrarySlopeFreeCellsToTheSamePhysicalAxesDec28",
          "sha256": "0e6e40ca0035f1a41e2179abe7503b11e0ab145405c2258c5958b2abef1e9c07",
          "bytes": 378168,
          "accepted_source_sha256": "e700e3013c647cbceb72b20b63b0326318073827aeed1d6b22109338249f5e6c",
          "original_source_sha256": "629a7af9bc4d6d38c694171d55667d05ab6200eaa31a7707cc84b7450df5fbc5"
        }
      ],
      "return_job": 161586166721,
      "run": "52252274238",
      "script_sha256": "fc1c7118a89e954a8d204ce20dfeec41cbde819c91807ff266876bcb71347b9d"
    },
    {
      "name": "H3-CI-Odd-Head-U4TheActualProjectedTwoHeadOneIndependentSelectedPairTableConsumesExactlyItsTwoCentreRatiosAndNativeSingletonOwnerBillDec28.tar.xz",
      "archive_bytes": 84828,
      "archive_sha256": "8c566061ae2ba6dda51b56c5bb9a50fa4cffac8d3b753f6a65b386aa572cd6e2",
      "format": "base64_parts",
      "parts": [
        {
          "commit": "7b8b22a8281359d393fa15b97aa9cab6ffc4cbb4",
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161586166721-H3-CI-Odd-Head-U4TheActualProjectedTwoHeadOneIndependentSelectedPairTableConsumesExactlyItsTwoCentreRatiosAndNativeSingletonOwnerBillDec28.tar.xz.b64.txt",
          "bytes": 113105,
          "sha256": "4f27115d86a43109eaf3e76ba1413a881c696c033839e704bb3ca34e0ef6f0c2",
          "blob": "31f4e51e7cf568ecd97533f4b4c2e59b274781fd"
        }
      ],
      "members": [
        {
          "name": "./U4TheActualProjectedTwoHeadOneIndependentSelectedPairTableConsumesExactlyItsTwoCentreRatiosAndNativeSingletonOwnerBillDec28.olean",
          "module": "U4TheActualProjectedTwoHeadOneIndependentSelectedPairTableConsumesExactlyItsTwoCentreRatiosAndNativeSingletonOwnerBillDec28",
          "sha256": "0b91390579ccc328352f50591cb222cd80c03693e5bd7d00452da5d42d086d10",
          "bytes": 288632,
          "accepted_source_sha256": "66285a4dab3ebc3f020feeddbc9532ed1744b78cd9a3d8fb9f025ecd65d0ddbe",
          "original_source_sha256": "66285a4dab3ebc3f020feeddbc9532ed1744b78cd9a3d8fb9f025ecd65d0ddbe"
        }
      ],
      "return_job": 161586166721,
      "run": "52252274238",
      "script_sha256": "fc1c7118a89e954a8d204ce20dfeec41cbde819c91807ff266876bcb71347b9d"
    },
    {
      "name": "H3-CI-Odd-Head-U4EveryOriginalProjectedDistinctNonzeroTwoDirectionHasOneCommonBaseFieldChartWithoutAnyAdditionalParameterDec28.tar.xz",
      "archive_bytes": 105456,
      "archive_sha256": "278fc87d4aa561c1dc2c9c3742916aa4a9c27268f0d14378887e33bab6b0634a",
      "format": "base64_parts",
      "parts": [
        {
          "commit": "230ef05f5b453b1919b4ba771fc508c75fb72ad6",
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161594694629-H3-CI-Odd-Head-U4EveryOriginalProjectedDistinctNonzeroTwoDirectionHasOneCommonBaseFieldChartWithoutAnyAdditionalParameterDec28.tar.xz.b64.txt",
          "bytes": 140609,
          "sha256": "9217b064152258ef84a3b13364d9d820bac57d556264d07d9b0d9550cdda3d0f",
          "blob": "2c5e6dc04b8851494f0fc4d1b9df934ed573cbb5"
        }
      ],
      "members": [
        {
          "name": "./U4EveryOriginalProjectedDistinctNonzeroTwoDirectionHasOneCommonBaseFieldChartWithoutAnyAdditionalParameterDec28.olean",
          "module": "U4EveryOriginalProjectedDistinctNonzeroTwoDirectionHasOneCommonBaseFieldChartWithoutAnyAdditionalParameterDec28",
          "sha256": "ed9853b743c1226d4a74dd4656ac950e89e8ac4780489849df205ad37fcb6dee",
          "bytes": 376120,
          "accepted_source_sha256": "6a7546ec066c45b142b8be4a7b220e2142b9c66d5c59662f07ca17e061c5a098",
          "original_source_sha256": "6c4b1f9e0f8b54029b03800fc4646ccf81f8cb2778d1a729a8581bd0b28c9951"
        }
      ],
      "return_job": 161594694629,
      "run": "52254922316",
      "script_sha256": "d3f27f4227bde5da8d1f969b238ba40c4113b40b863211f654df585eab608177"
    },
    {
      "name": "H3-CI-Odd-Head-U4TheActualInjectiveTwoPlaneProjectionWithTheSameRealOutsideSingletonsIsImpossibleByOriginalEquationEighteenDec28.tar.xz",
      "archive_bytes": 68440,
      "archive_sha256": "30e62e6f43d85a825534da2cb89744d14deedc6d6dff6ee0d62e303c5074b971",
      "format": "base64_parts",
      "parts": [
        {
          "commit": "7413d05bbffd7804364bc1f747fbd3e839a13680",
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161594694629-H3-CI-Odd-Head-U4TheActualInjectiveTwoPlaneProjectionWithTheSameRealOutsideSingletonsIsImpossibleByOriginalEquationEighteenDec28.tar.xz.b64.txt",
          "bytes": 91257,
          "sha256": "3dc0e09ccf3ed96a20bf97bbdb5f6d99ae39f9f8066416bb71e30d4f6a357945",
          "blob": "0145c2d6039cba5bc98f4d7b08cb72af7a12b17a"
        }
      ],
      "members": [
        {
          "name": "./U4TheActualInjectiveTwoPlaneProjectionWithTheSameRealOutsideSingletonsIsImpossibleByOriginalEquationEighteenDec28.olean",
          "module": "U4TheActualInjectiveTwoPlaneProjectionWithTheSameRealOutsideSingletonsIsImpossibleByOriginalEquationEighteenDec28",
          "sha256": "2a856e116b1036cf377fc3c909f0771810c07949f1e9d3b501e73c5c62ed6a03",
          "bytes": 229240,
          "accepted_source_sha256": "5bde1ee5dd14db8e5aed3d488a7044652e2b400cf08fd2c7385377917662b328",
          "original_source_sha256": "5a626cfcecd2e83be04282cc4261301090cd65f5bc0c20f26c129372a10fd00c"
        }
      ],
      "return_job": 161594694629,
      "run": "52254922316",
      "script_sha256": "d3f27f4227bde5da8d1f969b238ba40c4113b40b863211f654df585eab608177"
    },
    {
      "name": "H3-CI-Odd-Head-U4TheActualNormalizedProjectedTwoPlanePencilHasTheSameOriginalThreePlanePhysicalContractionsAndAllOriginalPairEquationsDec28.tar.xz",
      "archive_bytes": 108624,
      "archive_sha256": "3a7508f5b1b6497d93126f938e1e93fedbb73fb5f8020fe3ecdc42727d60a86a",
      "format": "base64_parts",
      "parts": [
        {
          "commit": "a0ff885b5ecf4f97f7ba036625e8f97e34ca261b",
          "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161597694131-H3-CI-Odd-Head-U4TheActualNormalizedProjectedTwoPlanePencilHasTheSameOriginalThreePlanePhysicalContractionsAndAllOriginalPairEquationsDec28.tar.xz.b64.txt",
          "bytes": 144833,
          "sha256": "be60baa2928ee7ecdf5747f0c13bf879eac9ae7c73c20d2c6f992c54abb989c0",
          "blob": "ab8746797ded1a20601efe9031582f6ba913f273"
        }
      ],
      "members": [
        {
          "name": "./U4TheActualNormalizedProjectedTwoPlanePencilHasTheSameOriginalThreePlanePhysicalContractionsAndAllOriginalPairEquationsDec28.olean",
          "module": "U4TheActualNormalizedProjectedTwoPlanePencilHasTheSameOriginalThreePlanePhysicalContractionsAndAllOriginalPairEquationsDec28",
          "sha256": "93d8676e08efe38259fb4c6de62df7f88b7990f2d233dabda86621c6ef8bf694",
          "bytes": 399008,
          "accepted_source_sha256": "9c4d13f686a5b5b236f1e612b6488468c9174d4897012e3fb975eec80dba2620",
          "original_source_sha256": "14f9a703e2bd8d24cde4e1ba9f9c1423660e86090ed53d53a608a86912f9711f"
        }
      ],
      "return_job": 161597694131,
      "run": "52255856917",
      "script_sha256": "d70a802fe250d0d19a1993ce8aaf625224f26b41bec3069124e6a2cee090e98f"
    }
  ],
  "selected_modules": [
    "U4EveryActualNonzeroThreeHeadCentreWithTheSameSelectedOriginalDirectionsIsExcludedByRealSeventeenAndEighteenOnOnePairTableDec28"
  ]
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
   if 'blob' in q:assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==q['blob'],q['path']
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
   if m['module']==manifest['required_accepted_external_literal_module']:
    receipt=json.loads(tr.extractfile('./'+m['module']+'.acceptance.json').read())
    assert receipt['object_sha256']==m['sha256'] and receipt['source_sha256']==manifest['selected_literal_source_sha256']
    assert receipt['runner']==str(manifest['literal_accepted_run']) and receipt['script_sha256']==manifest['literal_script_sha256']
    for phase in ('strict','type','original-axioms','K'):
     assert 'exit=0' in tr.extractfile('./'+m['module']+'.'+phase+'.metrics').read().decode()
    assert 'replaying '+m['module'] in tr.extractfile('./'+m['module']+'.K.log').read().decode()
    assert all(not(set(x[1].replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for x in receipt['original_axioms'])
   (A/(m['module']+'.olean')).open('xb').write(raw)
 print('accepted_original_archive',a['name'],a['archive_sha256'],len(a['members']))
assert len(list(A.glob('*.olean')))==48
print('all_accepted_original_nonstandard_raws_exact=48')
assert manifest['old_nonstandard_raws']==48
assert len(transport['prior_accepted'])==7
for arc in transport['prior_accepted']:
 b=decode(arc)
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as tr:
  for p in arc['members']:
   m=p['module'];raw=tr.extractfile(p['name']).read();assert len(raw)==p['bytes'] and sha(raw)==p['sha256']
   receipt=json.loads(tr.extractfile('./'+m+'.acceptance.json').read())
   q=next(x for x in manifest['new_modules'] if x['module']==m)
   assert receipt['object_sha256']==p['sha256'] and receipt['source_sha256']==p['accepted_source_sha256']
   assert q['source_sha256']==p['original_source_sha256']
   if p['accepted_source_sha256']!=p['original_source_sha256']:assert receipt['original_selected_source_sha256']==q['source_sha256']
   assert receipt['runner']==arc['run'] and receipt['script_sha256']==arc['script_sha256']
   assert receipt['standard_closure_sha256']==manifest['standard_closure_sha256']
   for f0,info in receipt['files'].items():
    bb=tr.extractfile('./'+f0).read();assert len(bb)==info['bytes'] and sha(bb)==info['sha256'],f0
   for phase in ('strict','type','original-axioms','K'):
    assert 'exit=0' in tr.extractfile('./'+m+'.'+phase+'.metrics').read().decode()
   assert 'replaying '+m in tr.extractfile('./'+m+'.K.log').read().decode()
   assert all(not(set(x[1].replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for x in receipt['original_axioms'])
   (A/(m+'.olean')).open('xb').write(raw)
   print('accepted_prior_centre_unit_reused_not_recompiled',m,p['sha256'])
assert len(list(A.glob('*.olean')))==55
patchdir=root/'patch-source-R8';patchdir.mkdir()
assert len(transport['source_patches'])==1
for q in transport['source_patches']:
 old=(C/'source'/q['filename']).read_bytes()
 assert sha(old)==q['old_source_sha256'];new=fetch(q)
 hs=lambda b:re.findall(r'(?ms)^theorem\b.*?:=\s*by(?=\n)',b.decode())
 assert hs(old)==hs(new) and len(hs(old))>0
 txt=new.decode()
 for bad,good in [
  ('letI : Infinite ℂ :=','let : Infinite ℂ :='),
  ('push_neg at noKernel','push Not at noKernel'),
  ('haveI:Subsingleton {j:Fin k//s j=s i}:=','have : Subsingleton {j:Fin k//s j=s i} :='),
  ('simpa only[H,contraction,Fin.sum_univ_two] using hh','simpa [H,contraction,Fin.sum_univ_two] using hh')]:
  assert bad not in txt and txt.count(good)==1,(bad,good)
 print('actual_four_remaining_R7_diagnostic_fixes_explicitly_verified')
 (patchdir/q['filename']).open('xb').write(new)
 print('R8_exact_headers_byte_identical',q['module'],len(hs(old)),q['sha256'])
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
assert len(rows)==meta['standard_variants']==10362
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
cp patch-source-R8/*.lean newproof/
df -k "$W";grep -E '^Mem(Total|Available):' /proc/meminfo
mapfile -t MODULES < <(python3 -c 'import json; print("\n".join(json.load(open("transport.json"))["selected_modules"]))')
cd newproof
declare -A VERIFIED_NEW=()
while IFS= read -r prev;do VERIFIED_NEW[$prev]=1;done < <(python3 -c 'import json;print("\n".join(x["module"] for a in json.load(open("../transport.json"))["prior_accepted"] for x in a["members"]))')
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
t=json.loads(P('../transport.json').read_text());patch=next((x for x in t['source_patches'] if x['module']==m),None)
if patch:assert patch['old_source_sha256']==q['source_sha256']
assert sha(m+'.lean')==(patch['sha256'] if patch else q['source_sha256']) and sha('Audit'+m+'.lean')==q['audit_sha256']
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
rep=dict(scope='new_local_physical_head_source_not_official_root',conditional_acceptance='strict exact_type original_axioms independent_K all accepted on this public runner; remote reader must read back/check artifact',module=m,source_sha256=sha(m+'.lean'),original_selected_source_sha256=q['source_sha256'],prior_returned_objects=[(x['module'],x['sha256']) for a in json.loads(P('../transport.json').read_text())['prior_accepted'] for x in a['members']],old_parents=[(x['module'],x['sha256']) for a in meta['archives'] for x in a['members']],earlier_new_objects={x['module']:sha(x['module']+'.olean') for x in meta['new_modules'] if x['module']!=m and P(x['module']+'.verified').is_file()},original_type_audits=q['audit_theorems'],original_axioms=[(n,a) for n,a in rows],object_sha256=sha(m+'.olean'),standard_closure_sha256=meta['standard_closure_sha256'],runner=os.environ.get('GITHUB_RUN_ID',''),capsule=os.environ['CAPSULE_ID'],script_sha256=os.environ['CAPSULE_SHA'],files={f:{'sha256':sha(f),'bytes':P(f).stat().st_size} for f in files})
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
 touch "$m.verified"
 VERIFIED_NEW[$m]=1
 accepted_count=$((accepted_count+1))
 printf 'H3_CI_NEW_LOCAL_ACCEPTED %s %s official_root_unchanged\n' "$m" "$(sha256sum "$m.olean"|cut -d' ' -f1)"
done
printf 'H3_CI_ODD_HEAD_ACTUAL_CENTRE_R8_FINAL_ACCEPTED=%s; official_acceptance=none\n' "$accepted_count"
test "$accepted_count" = 1
