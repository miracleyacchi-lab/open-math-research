# Executed exact checks
Local integer allocations 129104, random larger integer profiles 5000, H3 family arithmetic 9822. H2 b<=1000: 497502 formats, Farey gate383534,dense gate92393,union444836. H3 a4..8,b<=50:23785, Farey874,dense5177,union5552. Counts compare ONLY the two sufficient criteria, not all prior proof coverage or progress percentages.
Exact rank tests:142 cells,24 original partial matrices (including positive defects),8 auxiliary/core matrices a4..7,12 whole H2 supported matrices,18 whole dense H3 matrices a4..8 with h not divisible by a-2. All predicted ranks attained GF1009/1013. Initial scalar-only run timed out after six auxiliary checks; complete rerun with blocked elimination passed. Streaming invocation rejected before execution. Scalar integer elimination and exact bounded binary64 integer accumulation with asserted 2^53 bound, cast to int64 modulo; no numerical tolerance. No full enormous H3 family Jacobians, no Lean/official checker/submission. 
Archive friedland_farey_twolevel_20261212.zip CRC verified, SHA256 e1861125adad4bbfd158016fe2108a15908d8e32ded712e69d86728e8e6d8f98.
Executed sources/log SHA256:
check.py 426596b53b1bfb1fe0f286c248f421104c1c35a071966b385a86f7536be3ac36
fast_rank.py 6d600c1262ced35cd7be45eb66787eada2f01c94eabdf0fe5b3a056ccf3640e5
dense_check.py c4e8cad139f23434cc8d540ad8598460c0ab1dda4cdca5c3798027868dbe7c540
arithmetic.log ef4535cf31640155e0a71bc6572b33f2e5864245097bfc338992663d2f0126c6
ranks.log 67ac5466ad67e9b001bbe0f9c5a4dd07fff07c37642b4afc640f5536f5ae4f01
dense.log fe6d182d64c94c0c066cf8359dcd29ff005771626abe28b6df82e41d8be7c540
Use OPENBLAS_NUM_THREADS=1 python check.py arithmetic; python check.py ranks; python dense_check.py from archive. Compact arithmetic.py is transcription of criterion checks, not separately executed after packaging. No complete local checkout/workstream guard; additive blob budgets, route and nonforce expected-head update checked. No historical files changed.
