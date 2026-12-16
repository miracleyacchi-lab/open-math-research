# Independent first-pass audit of complete rectangular H3
2026-12-16 JST. Official target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Candidate: 406860f29b06ae98dba887dbedf753496ea0803d, Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md. Prior local work: 6bc4a83915108d5eb0334a8c0b540d52c9dbc6bd. This separate audit does not modify the candidate or claim official acceptance.

## Results
The candidate covers every strict admissible triple as written: 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)). The finite complement is obtained after general unbounded range theorems. The official statement is the full tangent map onto C^(abc) at a fixed r-list of factors with coordinates in {0,...,2abc}. The quantifiers match. R1.H1 proved, R1.H2 open; official PR 186426 merged Dec 11, 2026. Sources: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://github.com/lefttosolve2/open-math-agents/pull/186426 ; https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 .

- Top-level partition checked: axes 4..12, 13..24 with b>=65, 13..24 with b<=64, a>=25. In the latter, a>=48 versus 25..47, width b>=400a versus 4a<=b<400a versus b<4a; on the wide window t<=b vs t>b, on the near-square window c<=2L-6 vs c>=2L-5. Scope of referenced theorems checked at summary level, not every dependency leaf.
- Let L=a+b-2, E=ab-r. E=floor(abL/(L+c)); for fixed E>0, exact c plateau satisfies (r-1)L/(E+1)<c<=rL/E. Projection within one fixed r is legitimate: apply a surjective linear map on C to the literal tangent sum, hence tangent span at c_max gives span at smaller c with same r. Do not project across rank changes.
- Full Jacobian minor has integer coefficients and total degree <=2abc, so each variable has degree <=2abc. Successive univariate interpolation gives a nonzero point in the prescribed grid. The witness is chosen before the arbitrary tensor T, as required. The dimension count and dominance imply the generic rank. The upper equality outside strict H3 is also valid by pair quotient and c+1 general third factors as in the candidate.
- Independent direct enumeration: 365855 strict triples in the final narrow box. Counts: short 9064, first four gaps 2232, E<=3b 224761, lower 26430, upper b<=34 25726, upper b>=35 77642. All actual plateau lists equal the exact computed intervals. Interval counts 26430,15783,53416, respectively. Lower initial gates: canonical 13169, divisible 1192, reduced 255, other 11814. These are arithmetic, not rank evidence.
- PACKETS31 actual frozen JSON blob 1b1cfb1c2027e3589642cf7b80101c941f07b8af: independent decoding in connector execution checked 31 distinct triples, 481 plain, 22 charged (18 complete,4 color), 7 charged triples, total charge 111, derivatives 15758. All owner counts, target restrictions, slot capacities, charges and delivery passed. Minimum slack in each category was zero. No geometric claim from these counts alone.
- UPPER35 source blob a1ee9303d8f60bfb9c54c0b479e27cfadab357a4: transcribed actual 161 catalog rows plus three mixed rows, independently implemented modular kernel and rank routines on the ordered differential systems. All 1273 unique tests full column rank mod 1009; max 867 columns, total 120074, seed2 count 2. First 1262 completed before local time limit, then remaining 11 completed and combined log checked for unique keys and zero nullity. This is independent numerical reproduction, not byte-identical execution of original source, nor ambient tensor rank samples.
- Independent upper35 selector enumerated every c directly and checked coupled record/contact tests at the same k. Closed 53416 intervals representing 77642 triples; reduced terminal tail 441. Alternative route labels: marked/integer 7568, divisible 3597, positive 8578, marked/scalar 8045, reduced 248, higher/integer 6520, higher/scalar 18303, single/integer 217, single/scalar 337, mixed/integer 3. Different valid route choices from original. Conditional on proven geometric gates.
- LOWER34 special three-column record (17,17,99,6), c=61: independently generated full-rank F_j and Y using NumPy seed 420126 modulo 1009; q=(11,12,12,5,...,5). Central rank 36/36, six P_i of dimension 11, 22 private cells each. Actual exceptional residual matrix 2415 x 1452 had column rank 1452 in independent C++ modular elimination. Checks EXCEPTIONAL_COLUMNS (1),(4),(5) for this witness, not all ordinary-column tests or 3031 systems.
- Read and reviewed CROSS_COST section 1, CROSS_LIFTS, HIGHER section 1, THIRD sections 1-3, MARKED section 2, SPLIT_LADDER section 4, PACKETS31, EXCEPTIONAL_COLUMNS. The two incidence discounts are alternatives, not additive. The ordered record is an actual product quotient rather than independent substitute planes. Full-support flag movement and reverse cyclic conditioning were examined; no immediate contradiction identified. Recursive geometric dependencies (CONTACT_FLAG, HIGHER_RANK, FOLDED_CROSSES, FIRST_GAP and further inputs) still need a complete audit.

## Independent arithmetic replay
```python
from collections import Counter,defaultdict
from math import gcd
ct=Counter(); iv=defaultdict(list)
for a in range(13,25):
 for b in range(a,65):
  L=a+b-2
  for c in range(b+1,(a-1)*(b-1)):
   r=(a*b*c+L+c-1)//(L+c); E=a*b-r
   assert E==a*b*L//(L+c)
   label='short' if c<=L else 'gap' if c<=L+4 else 'E3' if E<=3*b else 'lower' if c<=2*L-6 else 'u34' if b<=34 else 'u35'
   ct[label]+=1
   if label in ('lower','u34','u35'):iv[a,b,r,label].append(c)
assert ct==dict(short=9064,gap=2232,E3=224761,lower=26430,u34=25726,u35=77642)
for (a,b,r,label),cs in iv.items():
 L=a+b-2;E=a*b-r
 lo=max(L+5 if label=='lower' else 2*L-5,(r-1)*L//(E+1)+1,b+1)
 hi=min(2*L-6 if label=='lower' else (a-1)*(b-1)-1,r*L//E,(a-1)*(b-1)-1)
 assert cs==list(range(lo,hi+1))
 if label=='lower':assert lo==hi
print(ct,Counter(x[-1] for x in iv))
```

## Reproducibility details and remaining audit
The independent full source files and logs are in the run's local ZIP, including coverage_independent.py, packets31_independent.mjs, upper35_independent.mjs, upper35_selector_independent.mjs, hot3_independent.py, rank_fast.cpp. The original frozen candidate includes its own complete scripts and logs under complete-rectangular-h3/. The independently generated code and full logs are not all duplicated in this GitHub report. No Lean or H2 changes. No third-party review, official checker or submission.

Next: dependency-ordered audit of all 3031 LOWER34 systems, the 11814 non-initial lower routes, and the unbounded a>=25 geometric/interval gates. The integrated candidate has no uncovered parameter range as written; independent certification of the entire integrated proof has not yet been completed. Do not equate an arithmetic coverage count with a proof of the geometric lemmas.
