# Executed exact verification
2026-12-11 JST. Archive friedland_small_width_frame_20261211.zip, CRC checked, SHA256 d6713d8318c7cc344de661ba53fc8b8516b4e8bab7006da068851123489dcc08. Exact proof SHA256 ce08421846a9fa5c569c13e9e02fa51bbdd23d3b3a3f341b0c341c5a4f2d76c5. Actual source/logs and manifest in chat archive; no large binary matrices committed.
frame.py: 164 literal local endpoint checks, both GF1009 and GF1013, e4..12 and five padded profiles; also 328 actual and limiting coefficient rank checks. All pass. The proof is symbolic, not finite extrapolation. enlarge.py: 15 actual profiles at both primes; base/floor/ceiling all match, including core remainder less/equal/greater than final row count. Scalar evaluation constraints are chosen by literal exact rank.
original.py, both primes: (3,14,23;r26)966/966; (3,14,24;r26)1008/1008; (3,15,24;r27)1080/1080; (3,32,55;r60)5280/5280; (4,12,28;r32)1344/1344; (4,26,63;r72)6552/6552. All12 pass.
arithmetic.py: b14..300 total44198 old4610 new15456 added10846 including41 perfect; b14..600 total178448 old9560 new45044 added35484 including93 perfect. These compare ONLY pure largest-axis partitions using prior widths2..7 with the new admitted width interval. At rho=1 old cost is zero and already succeeds for every format; the scan's conservative cost1 for additional larger widths does not change these Boolean counts. 3940 H2 and1980 H3 family controls. The arithmetic proof is independent of ranges.
Exact integer modular elimination uses bounded exact integer accumulation (no numerical tolerance). Initial streaming shell command did not execute; subsequent normal invocations completed. No original huge matrices, no Lean, official checker/submission, full repository guard or exhaustive historical audit. New paths and target routes checked; conservative changed-blob budget and expected-head update.
Source/log SHA256:
arithmetic.py a24a48953aa390cfb3aec4b25f165aae09dce01b7a546b46a3a9b5931e8773c9
enlarge.py 1399a956f64e3b1586a4beea34e65de3dd9c71e14af70666174b12ca3ab69f1c
frame.py 7c95ed6d7537273f1538552e55c2381d1fc24875697f701eb4e0b6d12f84ca5b
modrank.py 072580bd3ffee13e7f118638ca6d8e0e6bb1a23492b86aaf8052d1c256152f28
original.py 92ccdc7e4d57ec3e8a72d0aa5af79d7ec9e8547c825e7570d0e64e0170416844
arithmetic.log 958b7bd8dd71aaf1ed657e946b079d0a2a18089edbe77fc928e0080f7f342930
enlarge.log 438fe5cc9f3c92ab1f9b209ca2c225a9ad485547e53cf6b0fde6abf7a2cf0eb4
frame.log 5972a3425856716758e3be87f3f8b8b6e7fa9758aab0417635b06114d58a42fb
original.log cb75a44ccd79a3df4fdfecc180e07a06ed9998a56cc4863b9020aecd0d9a69bc
