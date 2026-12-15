# Reproduction and result status

```sh
python3 check-packing.py
python3 check-odd-packing.py
python3 literal-plan.py | node literal-check.js
python3 literal-odd-plan.py | node literal-check.js
python3 check-family.py
python3 check-small.py
python3 check-carry.py
sha256sum -c SHA256SUMS
```

Exact executions for this package:
```text
Even positive non-equality, a>=3t, R<tc: arithmetic b<=90, explicit allocation and scalar gates b<=42.
{'arithmetic': 300119, 'assignment': 11359, 'mixed': 681, 'no_unit': 1117, 'one': 922, 'prefix': 8639}
{"a":13,"b":13,"c":19,"t":4,"delta":10,"mode":"one","R":75,"epsilon":3,"seed":1,"modulus":1009,"rank":3211}
{"a":14,"b":14,"c":26,"t":4,"delta":6,"mode":"prefix","R":98,"epsilon":3,"seed":1,"modulus":1009,"rank":5096}
{"a":12,"b":15,"c":25,"t":4,"delta":2,"mode":"no_unit","R":90,"epsilon":3,"seed":1,"modulus":1009,"rank":4500}
{"a":13,"b":16,"c":27,"t":4,"delta":8,"mode":"mixed","R":104,"epsilon":3,"seed":1,"modulus":1009,"rank":5616}
{'a': 102, 'b': 10710, 'c': 12140, 'r': 577864, 'E': 514556, 'owners': 238}
201 exact integer checks; symbolic proof is in PERFECT_MIXED.md.
bounded small-constant assertions passed
Cyclic carry replays 14 donor groups for 27 targets; 15 groups available.
{"a":12,"b":12,"c":19,"t":4,"delta":1,"mode":"large_bridge","R":67,"epsilon":3,"seed":1,"modulus":1009,"rank":2736}
{"a":12,"b":12,"c":17,"t":4,"delta":5,"mode":"prefix","R":63,"epsilon":3,"seed":1,"modulus":1009,"rank":2448}
{"a":12,"b":12,"c":15,"t":4,"delta":9,"mode":"quartets","R":59,"epsilon":3,"seed":1,"modulus":1009,"rank":2160}
Odd positive non-equality, a>=3t, R<tc: arithmetic b<=90, explicit allocation and scalar gates b<=42.
{'arithmetic': 307896, 'assignment': 11812, 'large_bridge': 2818, 'mixed': 481, 'overlap': 11003, 'prefix': 8106, 'quartets': 407}
```

The packing tests check arithmetic and selected scalar gates. The seven literal checks use the actual third-factor schedules, including cases with perfect budget, and show full tangent rank over GF(1009). The family program checks formulas only; its general assertion is proved symbolically in the manuscript. The final program is exact small-constant verification for the bounded incidence inequalities, not a tensor search. None certifies the complete H3 problem, and Lean was not run.
