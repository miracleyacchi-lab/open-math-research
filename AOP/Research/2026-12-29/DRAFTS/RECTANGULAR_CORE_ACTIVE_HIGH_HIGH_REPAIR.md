# Actual second-order repair of an ACTIVE high-high deficit

Characteristic-zero mathematical proof, pending independent audit. Extends the previous inactive-diagonal family to a genuine moving-active-owner case. The compensation through two neutral coordinate blocks is explicitly evaluated. It yields new infinite partial e families for which the high column is entirely active and the prior all-inactive-high-high theorem is impossible.

## 1. Family and marked coordinate model

Fix c≥4, m≥c, n=c m. Put h=(c−1)(c m−1), q0=c²m, S0=c m+c−1, j=c−1, k=j c m+1, t=j(m+1), e=k−t=j(c−1)m−j+1. Then k h−e q0=(j−1)c m−c+1 lies in [0,h), so k=ceil(e q0/h). Also 1≤e<h. The balanced grid has high row degree R=j m+1, other rows R−1, high col degree C=c, other cols C−1=j, and R+C=t+2.

Use the full rectangular core ambient space in two binary summands and independent grid pure marks p_i=(E_i,t_i E_i), where E_i=e_a⊗e_b. All t_i finite nonzero pairwise distinct, freely variable. Initial marked span graph is D E_i=t_i E_i; actual quotient tangent U_i is row and column of i and L_i their annihilator, as in the proved prior notes. Choose k active labels with generic relation rows β_i∈C^e (any at most e independent), zero others. For cell z let I_z active owners outside its row/column; N_z=|I_z|. Initial weighted map A0 is direct sum by coordinate z with rows β_i for i∈I_z. Deficit if N_z<e, surplus if N_z>e, dimensions as before.

Here is the actual active grid, zero-based indices:
- column 0 is active in every row;
- row 0 is active in columns 0,...,j m;
- each of the j m high-row-active low columns 1,...,j m is active in all low rows except one, assigning omissions cyclically through the c−1 low rows. Thus each low row has exactly m omissions;
- the remaining m−1 low columns j m+1,...,c m−1 are active in every low row and inactive in row0.

Every low row degree is (j m−m)+(m−1)+1=j m; high row0 degree j m+1; high col0 degree c and each low col degree c−1. Hence the balance is as stated. From e−N_z=rowload+colload−1_active−t, all and only these deficits occur:
- the high-high ACTIVE label q=(0,0) has unit deficit;
- each inactive high-row low-column label q_l=(0,b_l), b_l>j m, has unit deficit.
Every active low-low cell is surplus1; inactive low-low cells and all active mixed high/low cells are neutral. No other deficit or surplus.

Assign each inactive unit deficit q_l to a low-row active p_l=(a_l,b_l) in the same column. These sources are distinct. Choose also a surplus p=(a',b') with b'≤j m (active low-row cell in a high-row-active low column). Such cells exist because c−2 low rows are active in each such column. Neither p nor its column was used by an inactive assignment. Put r0=(0,b'), s0=(a',0); these two adjacent mixed cells are ACTIVE NEUTRAL, so |I_r0|=|I_s0|=e, independent β bases. We will repair q by a genuine active-owner product deformation toward p, through the Schur complement of those neutral cells.

## 2. Mark deformation and support of the exact raw matrix coefficients

Move each inactive q_l in A toward p_l by its own independent scalar η_l. Move the ACTIVE owner q by its own scalar δ in both A and B:

e_0 in A ↦ e_0+δ e_a',
e_0 in B ↦ e_0+δ e_b'.

Keep all binary scalar t values fixed. All other pure marks fixed. The first-binary matrix is X=I+U with moving columns only q,q_l. Their output changes lie entirely in fixed active coordinates: the q column has δ E_r0+δ E_s0+δ² E_p, and each q_l has η_l E_p_l. None of those output coordinates is a moving label (r0,s0 are fixed active, p and p_l low-low fixed active). Thus U²=0 exactly; second-binary increment V has those same supports and V U=0. The genuine graph map is

Y X^{-1} = D + (V−DU),

with exact off-diagonal entries (z,source q') equal to (t_q'−t_z) times the corresponding coordinate variation: δ at (r0,q),(s0,q), δ² at (p,q), η_l at (p_l,q_l). There are no other or mixed entries.

Choose regular conormal row bases with fixed free coordinates outside each original owner row/column, solve tangent constraints on the original nonzero pivots. For every FIXED active owner i≠q, its actual tangent columns change only through this graph; if a moving label q' lies in its row/column the tangent column at q' shifts by the indicated graph entries; the source coordinates z of those entries are fixed labels, so any of them that is a tangent pivot remains an unchanged tangent column. Consequently each free conormal row e_z acquires only the coefficient at moving coordinate q' given by (t_q'−t_z)/(t_i−t_q') times the entry's scalar δ,δ² or η_l, when i∈I_z\I_q'. This formula holds exactly, not only at first order, because the shifted pivot coordinates themselves do not move.

For the MOVING active owner q, write its conormal row initially e_p, or any exterior coordinate e_z. Its own binary derivative tangent is the first binary vector E_q+δ E_r0+δ E_s0+δ² E_p. Its A variation at a''≠0 has first binary vector E_{a'',0}+δ E_{a'',b'}, and B variation at b''≠0 has E_{0,b''}+δ E_{a',b''}; their quotient images are given by t_q I−(moving graph). A variation uses low-row columns only, unaffected by graph entries at moved row0 labels. B variation at a fixed active high-row label similarly unaffected; at a moving inactive q_l it receives precisely the η_l graph term into p_l. Thus the solved conormal coefficient at mixed pivot coordinate (0,b'') is a linear δ term from source (a',b'') plus, only for q_l, its η_l term from p_l. The coefficient at mixed pivot (a'',0) is linear δ from source (a'',b'). In particular the conormal row e_p has coefficients at the two neutral pivots

λ(r0)=−δ (t_q−t_p)/(t_q−t_r0),
λ(s0)=−δ (t_q−t_p)/(t_q−t_s0).

The own binary constraint then gives

λ(q)=δ²[(t_q−t_p)/(t_q−t_r0)+(t_q−t_p)/(t_q−t_s0)−1]

for this row e_p. For every other free conormal row of q, its own coefficient at q has zero δ² (because the only mixed coordinates in the binary tangent are r0,s0 and their δ coefficients arise only from free row p). Neither r0 nor s0 has an η variation (both fixed active marks), so the own coefficient has no η or δη term.

We have thus proved that the *raw* weighted map near the coordinate tuple is exactly of the form A=A0+δ A1+δ² A2+Σ_l η_l B_l. Every B_l has output ONLY at its coordinate q_l and source ONLY the coordinate p_l; it agrees with the actual inactive unit repair formula (also for owner q at the corresponding B variation, with coefficient (t_q_l−t_p_l)/(t_q−t_q_l)). The δ-linear coefficient at output q comes only from neutral sources r0,s0 (fixed owner graph transfers), and the δ² coefficient there comes only from source p. The δ-linear coefficient from any initial surplus kernel to neutral outputs r0,s0 can only come from source p, via the moving owner's two own mixed-pivot coefficients above.

## 3. The Schur coefficient repairing active q

Pick initial source/output splittings coordinatewise into kernel + complement and image + cokernel, with A0 invertible complement→image. Eliminate its invertible block. The resulting kernel→cokernel Schur matrix has the following exact degree properties at target q:
- no degree-one coefficient (A1 to q uses r0,s0 which have no initial kernels, and B_l output q_l);
- at degree two, every ηη or δη coefficient vanishes. For the direct raw coefficient this was just proved. For the Schur correction only the product of two linear coefficients could contribute: q-output A1 uses only complement source coordinates r0,s0, whereas B_l kernel outputs q_l (distinct); q-output B_l is zero. Thus every product involving an η coefficient vanishes at q;
- its δ² induced coefficient is supported ONLY on the source kernel at p. The raw A2 has that support, and in the Schur correction the only possible intermediate neutral blocks are r0,s0 (as q-output A1 uses them), and kernel-to-r0/s0 A1 comes exclusively from p.

Let θ be a nonzero relation in the initial coordinate p kernel, so Σ_{i∈I_p} θ_i β_i=0; |I_p|=e+1, each θ_i nonzero by generic β. The moving owner q∈I_p contributes at δ order to r0 the vector −(t_q−t_p)/(t_q−t_r0) θ_q β_q and to s0 the analogous vector with denominator t_q−t_s0. To compensate them at first order, add regular complement source rows at neutral r0,s0 via their unique β-basis representations. Write β_q=Σ_{i∈I_s0} b_i β_i. The compensation coefficients at source s0 are +(t_q−t_p)/(t_q−t_s0) θ_q b_i. There is an analogous r0 representation. These are genuine inverse neutral coordinate blocks, not arbitrary supplies.

Choose one active owner i=(0,b'') in high row0 with b'' distinct from 0,b'. Such label exists (j m≥2). Then i∈I_p∩I_s0, i∉I_q, i∉I_r0 and i∉{q,p,r0,s0}. The direct δ² graph transfer from p to q for this fixed owner i has coefficient (t_q−t_p)/(t_i−t_q) θ_i β_i. The first-order graph transfer from neutral s0 to q has coefficient (t_q−t_s0)/(t_i−t_q) on its owner i row. Applied to the compensating coefficient above, it contributes (t_q−t_p)/(t_i−t_q) θ_q b_i β_i to the Schur (the sign has been incorporated by the compensating + coefficient). Their sum is

(t_q−t_p)/(t_i−t_q) · (θ_i+θ_q b_i) β_i mod span β_{I_q}.

No r0 compensation term has this denominator because i∉I_r0. The moving owner's direct own-q δ² coefficient involves only t_q−t_r0 and t_q−t_s0, regular at t_q→t_i. All other owners' direct and compensation terms at q have different denominators t_j−t_q (j≠i), regular in that scalar limit. Thus this is the only possible pole at t_q=t_i in the induced coefficient.

It remains to check the scalar θ_i+θ_q b_i is generically nonzero; this is a real geometric rank obligation. Let T=I_p\{q}, an e-label basis of relation rows. The coordinates of β_q in T are −θ_j/θ_q. We compare coordinate i of β_q in T and I_s0. The latter is a different e-label basis: p and s0 share the same low row a' but have columns b' and 0 respectively, so T contains the c−2 other low-row active labels in column0 (excluding row a' and q), while I_s0 excludes all column0; those sets are nonempty because c≥4. Conversely I_s0 includes c−2 column-b' active labels other than p omitted by T. The common label i exists as specified. Pick j0∈T\I_s0. Vary β_j0 by adding λ β_i with all other relation vectors fixed. This leaves both basis ranks valid (an elementary column addition in T, no change in I_s0), leaves the I_s0 coordinates of β_q fixed, and shifts the T coordinate at i by −λ times its coordinate at j0, nonzero generically (all coefficients of the unique p relation nonzero). Thus the two coordinate functions at i are not identically equal on generic relation rows. Equivalently θ_i+θ_q b_i≠0 on a nonempty open. Choose generic β there and still all e-subsets independent.

Since i∉I_q and |I_q|=e−1, β_i has nonzero class in the one-dimensional q target cokernel. Let t_q→t_i holding other scalar values distinct, including t_p,t_r0,t_s0. The nonzero pole coefficient above proves the induced q δ² coefficient on the source p kernel is a nonzero rational function of all t values. We then choose genuine distinct scalar values, not the collision itself. This completes the actual second-order repair of the active high-high q, including the necessary first-order Schur compensation.

## 4. Combine all unit targets without interference

Each B_l gives an ordinary inactive unit-deficit induced coefficient from its assigned source p_l to target q_l at its own η_l order. It is nonzero generically by the same one-owner scalar pole proof as the independently verified first-order repair (choose i∈I_p_l\I_q_l, unique source relation all coefficients nonzero, class β_i nonzero). Each chosen source p_l is distinct from all others and from p. These individual nonzero rational coefficient conditions and the active q coefficient condition are simultaneous nonempty opens in the same free β,t parameter space; no simultaneous pole specialization is asserted.

Take the square Schur submatrix with all deficit rows (q and q_l) and chosen source kernel columns p and p_l. Its q row has degree ≥2, with only degree-two monomial δ² supported on p, nonzero coefficient. Each q_l row has degree≥1, and its η_l-linear coefficient is supported only on p_l, nonzero; no other η variable contributes to that row at degree one. Its δ-linear coefficient may occur on other sources, which does not matter. The coefficient of the determinant monomial δ² Π_l η_l is therefore exactly (up to sign) the product of the active q coefficient and the assigned unit coefficients: the total degree is the minimum possible, forcing the degree-two q term and degree-one terms for every unit; the q term already consumes both δ powers, so every unit takes its corresponding η term. It is nonzero. Thus for genuine small finite δ,η perturbations the actual weighed map has maximal column rank e q0; all pure marked tangent pivots stay open. This is a verified multivariate Schur minor, not a first-order argument applied to moving-active owners without their extra tangent contributions.

## 5. Consequence

The core partial witness uses exactly k=ceil(e q0/h) active relation rows. Its nonempty rank open intersects the generalized singular h-tail admissibility opens, and arbitrary subsequent h-tail blocks extend it using e owner rows per block. Thus it supplies the expected fixed-rank column-full result for all enlarged formats of the earlier S≡S0 mod h with relation remainder e; full h-slot groups use the previously proven full square. The separately audited complete-format-infinitude corollary then produces infinitely many actual all-rank formats by choosing additional tail distributions to make this partial remainder critical and the next layer divisible.

The prior primal test fails: floor(q0/S0)=c−1 for m≥c, k−(c−1)t=j(m−c+1)+1>0. Both sign-specific coarse packing orientations miss by 1: C=q0−k=(c−j)c m−1=c m−1 with j=c−1, while their required c L_C or n L_C equals c m respectively. The high-high cell is necessarily active because the high column has full degree c, so the previous all-high-high-inactive second-order condition cannot apply. Hence this genuinely extends the symbolic families beyond all those tests. No claim of full conjecture closure.