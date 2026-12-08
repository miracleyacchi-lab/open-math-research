# Independent review: exact forest-cluster capacity

Reviewer: `/root/uniform_proof`, 2026-12-08. Reviewed source:
`/workspace/scratch/811277683bbe/continuation_allocation/FOREST_CLUSTER_CAPACITY.md`,
SHA256 `9c0ec8eb9bb2cde95c0c24098e76d8632302b0d0d548d30bdd004cc9e65982f6`.

**Conclusion:** no mathematical gap found in the exact optimization or
its stated fixed-donor-count transfer consequence. This is a symbolic
review, with no new tests, and does not certify the entire predecessor
corpus or a Lean formalization of the geometric transfer.

## Frozen interfaces

The frozen `FOREST_COLLISION_TRANSFER.md` hash
`2cd21ef4e33d1d6263e2fd2258b318284f3cbac038ac85a43afccc3e693100e9`
and `REPEATED_PAIR_DONORS.md` hash
`2d9e06f3d04fb7999e6c1d5a614fc9262010d8bfd1149b14ddedd17c265db1f5`
match their manifest. I read the forest theorem and the repeated-slope
definition and saturation construction. Its collision statistic is
`b=2C`; hence its balance condition `2 max b_j≤b` is exactly
`2 max binom(k_j,2)≤C`, and saturation with `r−t` external arms is
equivalent to `C≤(m−1)t−H`. The zero-cost case is explicitly included
in the repeated-slope theorem. All-singleton partitions for `t≥2`
therefore respect both inherited balance inequalities.

## Exact minimum at prescribed supply

At fixed `s=t−P`, balancing two cluster sizes differing by at least two
strictly decreases cost; this proves the unrestricted balanced minimum.
For a balanced partition with `u>0`, the cost balance reduces exactly
to `(s−2)(q−1)+2u≥4`. Its complete failures for `s≥3` are `q=1,u=1`
(`P=1`) and `q=2,s=3,u=1` (`t=7,s=3`). The first case is impossible
for every partition; the second has the admissible cost-six partition
`(3,3,1)`, one above its unique cost-five minimum. The `s=1` exclusion
and `s=2` equal-size/even-total condition follow directly from the size
balance. No further exceptional case is missing from the table.

## Closed inverse and endpoint corrections

For the proposed `z`, the inequality
`binom(k,2)−zk+binom(z+1,2)=(k−z)(k−z−1)/2≥0`
gives a lower bound excluding every `s<s0`. The bounds
`t/(z+1)<s0≤ceil(t/z)` split the construction correctly: when
`s0≤floor(t/z)`, the balanced quotient is exactly `z`; otherwise
every balanced cluster is at most `z` and its cost is at most
`(z−1)t/2≤c0`. Thus the displayed closed formula really is the least
unrestricted cluster count, including `c=0` and the clamped one-cluster
endpoint.

Starting from `max(s0,2+(t mod 2))` imposes exactly the `s=1` and odd
`s=2` exclusions. The only remaining corrections are `s=t−1` and
`t=7,s=3,c<6`. Increasing `s` cannot raise the unrestricted minimum;
the classification then proves the corrected partition is feasible.
The order of the two corrections creates no extra boundary case.
For `t=2,3`, and for budgets `c=0,1`, the returned supply is correctly
zero. The listed `M_star` is the capacity of the exhibited partition,
not an unproved optimum for the separate one-color objective.

## Transfer consequence and limits

With fixed donor counts and nonnegative budgets, `W≤ΣP_star` is
necessary for any admissible cluster choice. The exhibited optimizing
partitions are sufficient when also `w_max≤ΣM_star`, by the frozen
total-demand/single-color matching gates. Since each cluster satisfies
`floor(k/2)≥(k−1)/2`, these gates reduce exactly to `W≤ΣP_star`
under the stated nonconcentration hypothesis `w_max≤W/2`.
Uniform demands with at least two receivers are included. The document
correctly does not claim an iff in the concentrated case: a different
partition could improve single-color capacity while supplying fewer
total edges.

The fixed donor counts, receiver eligibility, common total-point budget,
and actual forest transfer hypotheses remain conditions. Therefore
neither full odd-square feasibility nor a tensor defect follows from
this arithmetic theorem. The earlier receiver convexity result is
identified as inherited rather than counted again as new.
