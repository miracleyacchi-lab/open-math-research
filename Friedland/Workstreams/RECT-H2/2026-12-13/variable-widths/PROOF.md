# Variable pole counts on the right

Use the earlier binary path notation and the shared interpolation theorem. For every high group b on the right choose an integer h(b) between zero and n. Suppose
\[
 a>0,\quad g>0,\quad n\ge1,\quad a(n-1)\le 2g,\qquad
 \sum_b h(b)\le d,\qquad
 ad\le4u+d+\sum_b\min(g,ah(b)).
\]
Then PoleCompression.slots_variable gives the complete local data. JointWitness.of_slot_data yields the local complex witness. Taking equal owners at the required rank yields the bounded grid conclusion.

Reserve h(b) low nodes for b, disjoint across groups. Use independent rows indexed by b, a high input, and the first h(b) poles. The Cauchy numerator argument works separately for each group, including a group with zero assigned poles. This is VariableRows.lean.

One set of left selectors must serve every right group. Number left rows from zero. Row j selects input j modulo a at pole floor(j/a). For group b use the first min(g,a h(b)) rows. Division with remainder makes the map from these rows into the independent system injective. Select the rows of the actual joint matrix and apply rank monotonicity. This proves the displayed sum bound without choosing new parameters for a different group.

VariableWidth.Test takes n=ceil(g/a), distributes d slots as evenly as possible, then caps each count at n. For (33,48) the ceiling is 58 and (a,g,u,d)=(8,9,10,18). Eight groups have size two and two have size one. The rank contribution is at least 8×9+2×8=88. The required lower bound is 144−58=86. The earlier uniform allocation did not reach it.

VariableWidth.to33 covers all allowed widths through 33. VariableWidth.through41 covers all allowed widths through 41 except (34,46), (35,46), (36,48), (37,48). VariableWidth.iff_remaining proves equivalence with the remaining family. This is a partial result on the official H2.

Compile VariableRows, VariableRank, VariableWidth and VariableAudit after OuterRange.
