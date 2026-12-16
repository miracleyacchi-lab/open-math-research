# Exact quarter-rate marked cores, high numerators

Lean 4.33.1 build order WideQuartData34 (imports WideRecord29),
WideQuart34P0/1, WideQuartRegistry34. Sources contain the full DAG;
no Python or native rank result is trusted. The elaborator emits
proofs from the inductive Route constructors, the already checked small
inverse, and kernel reductions of natural arithmetic. These modules
prove membership and exact split derivations, not standalone GridSpan.

Every odd p with 4a<2p and p+12<4a for each 13≤a≤24 is covered:
150 rates, 85 using size 1 and 65 using two sizes, hence 215 marked
cores. The two shards store 11,486 and 10,282 split DAG nodes.
To repeat this finite verification use the Lean sources themselves.
