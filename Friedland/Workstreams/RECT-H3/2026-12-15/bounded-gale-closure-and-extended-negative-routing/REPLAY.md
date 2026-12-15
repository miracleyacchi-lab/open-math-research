# Replay boundaries and checks

```sh
python3 check-box.py
python3 check-fractional.py      # NumPy
python3 check-new.py
python3 check-adjustable.py
python3 check-exact-radial.py
node bounded-filter.js
node bounded-rescue.js | python3 last80.py   # NumPy
node check-variable.js
node check-euclid.js
node check-multicast.js
node check-small-y.js
sha256sum -c SHA256SUMS
```

The three bounded stages are separate: integer necessary filter, ordinary star allocations with independent verifier, and exact finite-field first-order certificates arising from the original tangent Jacobians. The last 80 are a fixed finite list; see [the output](last80.log). The characteristic-zero inference is in BOUNDED_LAST80.md. The 83 fractional-packing matrices are exact local arm tests; the negative replays are finite allocation and local-model checks, not general-proof substitutes. No Lean check or upstream submission.

```text
endpoint upper 2459/6400 < 3/7
endpoint upper 3466801/8184960 < 3/7
sharpened bounded outer box: k<=435 a<=436 b<=911 c<=1213
fractional pure-arm rational endpoints passed
pure-arm packing mod 1009 passed: 83 local matrices, 27 with mixed arms
Exact bounds, 26 finite three-star partition checks, and 3 strict cubic-band examples passed.
{"cases":7,"totalTemplates":878679,"totalBridges":92692,"tinySteps":153,"remainder":5,"boundary":2,"family":2380}
{"cases":2,"totalTemplates":609221,"totalBridges":33751,"tinySteps":0,"remainder":2,"boundary":0}
{"n":57519804,"pos":1211270,"max":[98,162,208,97],"maxes":[[98,112,176,5031,33,137,[96,97]],[92,162,208,6740,37,172,[91]],[92,162,208,6740,37,172,[91]],[98,112,176,5031,33,137,[96,97]]],"x":21734,"sigs":112135}
Star rescue: 21,654 verified plans from 21,734; 80 remain; maximum tensor dimension 40,664.
All 80 exact derivative matrices have full column rank; last output: 26 34 46 391 2944 2944 2944.
adjustable aspect endpoint inequalities passed
example gate only: 10000000 10000000000 1000000000000000 d = 990979979892 E >= 2L: True
example gate only: 10000000 10000000000 99998990998980731 d = 100000 E >= 2L: False
example gate only: 10000000 10000000000 98041126130654485 d = 200000000 E >= 2L: False
{"formats":12,"clusters":29982,"owners":1290093,"shared":2835,"perfect":2,"cyclic":5,"rankModels":54}
Small-Y supplemental author replay: 19 strict formats, covers Y=1..19, 271750 owner assignments and 65197 shared units.
```
