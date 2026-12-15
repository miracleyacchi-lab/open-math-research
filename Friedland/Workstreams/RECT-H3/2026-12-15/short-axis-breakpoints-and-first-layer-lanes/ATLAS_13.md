# a=13 short-third checkpoint audit and literal nested derivative

**M+C.** Both ledgers pinned 3f1cefd. Depend on G59 exact +2,+2,+a induction (7b3cb38) and a prior b≤3a base. The arithmetic upper bound for fixed a and gap uses D=a+s−2, δ=a−s−2, critical real r=ab/2−aδ/4+aDδ/[4(2b+D)]; scan b=3a+1 through ceil((aDδ−D)/2)+3, keeping only actual budget breaks. At a=13 there are 55 breaks. Compute canonical t=max {j≤a−1:j(L−j+1)≤E}; 32 satisfy E≤tL and are discharged by the archived positive G9/G28–34+WIDE patchwork. There remain 23 exact seed targets.

## Fast repeated profile blocks

Draw generic actual x_i,y_i and use their rank-r radial span to quotient third tangent arms. At z_i=e_{g(i)}, split r labels into small n and large n+1 groups; r/c=n+K/c. The true derivative C(Z) from the kernel to cokernel has group (g,h) block
\(K_g \operatorname{diag}(Z_{ih} I_L)_i M_g B_h\)
with exact null bases. Partition group indices into d identical profile batches if d divides both large and small counts. Allow Z entries only within each batch, giving a **literally block diagonal** derivative. One exact representative block rank can certify all d blocks: permutations transport the actual witness; all nonzero minors impose finitely many nonempty open conditions on the same original raw pair/allowed-Z variables. Their opens intersect along with generic baseline ranks. If the smallest batch is structurally rank-deficient, merge according to a divisor d′ of d and rerun; a failing particular pattern isn't a defect.

To avoid huge exterior elimination in the largest perfect batches, one allowed witness specializes all *outside* first factors to coordinate axes, with balanced counts and independently generic outside second vectors in each first row. The outside annihilator is the direct sum of the second-span annihilators in each row. Impose the remaining selected radials exactly on that space, and evaluate group tangents exactly; verified group ranks the same as their generic formula min(E,t(L−t+1)) are required explicitly. This is an actual factor specialization, not keeping only a dimension count. Simultaneous generic opens do not require every batch to share the same specialized exterior coordinates.

For \((a,b,c,r)=(13,754,756,4872)\), this computes a genuine GF(1009), seed-1, **1850×1850 full-rank block**, 84 batches. The full dense derivative would have 155400 columns, which was not run. The repeated profile lift applies as above.

## Nested perturbation for near-perfect, nondivisible profiles

A first literal perturbation uses Z^0 supported within unequal first-level batches. Then C^0 is block diagonal and has honest kernel/cokernel bases (some blocks are deficient by one or two). Add Z(η)=Z^0+η Z^1, with Z^1 supported between sending and receiving batches. The second matrix from ker(C^0) to coker(C^0) has blocks \(L_i C^1_{ij}R_j\), with \(L_i,R_j\) their exact null bases. When its column rank is full, pivot elimination over the η-power series ring proves C(Z(η)) has full column rank. Use the original raw third factors \(z_i=e_{g(i)}+\epsilon(Z^0_i+\eta Z^1_i)\); at a nonzero η with full derivative, the existing outer epsilon first-derivative lift yields a nonzero literal full tangent minor. All entries are reductions of integer/rational chart expressions, so a nonzero modular certificate gives characteristic-zero nonvanishing. This is one doubly specialized original perturbation, not an abstract rank/capacity approximation.

Two completed exact seed-1 cases:
* (13,176,179,r1119): 44 batches of (one large, three small) deficit 1, and one (one large, two small) surplus 46. Exact final nested rank 44 from 44 columns and 46 rows.
* (13,177,183,r1135): 35 (one large, four small) deficit 2 and two (one large, three small) surplus 36. Exact final nested rank 70 from 70 columns and 72 rows.

The completed replay covers all 23 negative checkpoints (18 repeated-block cases and five nested cases); see ATLAS_13.log and ATLAS_13.json. Together with the 32 canonical-positive checkpoints, the pinned small-width result and the G59 plateau lift this proves every strict short-third width and gap at a=13.
