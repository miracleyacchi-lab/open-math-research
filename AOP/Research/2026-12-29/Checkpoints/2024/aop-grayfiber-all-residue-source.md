# Arbitrary-order all-residue mixed scalar induction along actual Gray fibers

Paper-level mathematical theorem, not a Lean result, not an AOP solution outside the stated guards. Work based on the physical scalar row argument of CP1877, but the retained off-axis product now has arbitrarily many factors. It closes actual adjacent critical ranks even when the ordinary critical rank is not divisible by a block width, without assuming a generic mixed child theorem. Characteristic zero throughout.

## 1. Exact statement

Let X be the Segre product of actual finite positive vector widths, with ambient vector dimension P and affine tangent dimension F0=L0+1. Suppose its ordinary tangent span is independent for t0=ceil(z+132) generic points, where z is defined below (equivalently it is independent for every t≤t0 by deletion). Adjoin one actual factor of width d and any number k≥1 of further actual factors with respective widths c1,...,ck≥2. Write M=product c_l, H=sum(c_l−1), F=L0+d+H, z=P/F. Assume

- d≥4;
- H≤L0/8, d≤L0/2, MH≤F;
- z≥264, d z≥128F, H z≥400F.

Then the new Segre of ambient dimension dMP and affine tangent width F has the expected **ordinary** affine secant dimension min(rF,dMP) for every rank r. In particular the statement covers every integer residue under these guards, including nonperfect adjacent ranks. The independent core input is ordinary only, not a marked/mixed input.

## 2. Literal coordinate split and rank-open fact

For all added axes use their actual coordinate bases. Distinguish d states i=1,...,d of the first new axis. Words j in the product of the other axes form the Hamming graph (words adjacent when they differ in exactly one coordinate). Each word has degree H. Use an actual Hamilton path through this graph: for one axis enumerate its symbols; for one additional axis concatenate the path of the remaining factors in alternating forward and reverse orders, once per symbol of the new axis. The end and start of consecutive lists have identical remaining coordinates and differ only in the new symbol. Induction gives a path visiting each word exactly once. Number the words in this order j=1,...,M.

At a coordinate state (i,j), place t_ij ordinary points of X. For fixed pure core labels q, the actual tangent span has separate coordinate-word blocks. In block (i,j), own full tangents have raw width F0 t_ij; each ordinary owner at another word differing in only one added coordinate contributes one true pure q scalar column. In particular, if s_j=sum_i t_ij, the raw column count is

   R_ij = L0 t_ij + s_j + sum_{j'~j} t_i,j'.

Use a separate raw tangent frame for each ordinary owner: own core affine tangent columns and one chart-direction column for each non-own added coordinate value. This is a basis of the actual affine tangent at that owner (the common radial is included only in the core frame). Its columns depend algebraically on actual parameters in a local chart. Thus splitting by coordinate words is an exact specialization of the original ordinary tangent matrix, including all actual radial columns.

We use the following rank-open fact throughout. In a block, its own t generic pure core labels (t≤t0) have independent full tangent columns. Any collection of distinct other generic pure core labels, independent of those own labels, contributes scalar columns of rank min(number,P−F0 t) in the quotient by the own tangent span. Pure core tensors span the core ambient space, hence their projections span every such quotient; select them successively as needed. This proves nonempty rank-open conditions for every stipulated subset. Any finite list of such conditions holds simultaneously on the same irreducible product of all actual core pure label parameter spaces, even when labels recur in different blocks. In particular:

1. The original block has maximal rank min(P,R_ij).
2. At an overfull block, restrictions of any k actual incoming scalar coefficient functionals to the original raw kernel are jointly onto C^k, provided k≤R_ij−P and they are distinct. Indeed deleting these k original columns leaves full row rank, so an arbitrary combination of the deleted columns can be cancelled by the retained ones.
3. At an underfull block, any k distinct pure labels not previously present in it contribute independent classes in its cokernel provided k≤P−R_ij.

These facts concern actual shared pure labels, not independent artificial Hom entries. The open conditions below always involve only finite lists.

## 3. Exact populations and local surplus/deficit

For p=floor(dMP/F) and also p=ceil(dMP/F) set Ω=dMP−Fp. Then |Ω|<F (and Ω=0 in the perfect case). Set

   s_j = floor(jp/M)−floor((j−1)p/M), 
   δ_j=s_j−p/M,  x_j=s_j/d.

Thus sum_j s_j=p, |δ_j|<1, and every prefix sum of δ_j is in (−1,0]. Since p/M differs from dz by less than 1/M, |x_j−z|<2/d≤1/2. Define the net signed room in fiber j by

   e_j=dP−(L0+d)s_j−sum_{j'~j}s_j'
      = Ω/M−(L0+d)δ_j−sum_{j'~j}δ_j'.

We have sum_j e_j=Ω, |e_j|≤2F. For each proper prefix define T_k=sum_{j≤k} e_j; then

   |T_k|≤F+(L0+d)+MH≤3F,

using the bounded prefix sum of δ and the crude bound M H on the remaining neighbor terms.

Choose two fixed donor subsets I,J⊂{1,...,d} of size m=floor(d/2) differing by swapping exactly one state (so their intersection has m−1 states). Alternate I and J along the Hamilton path. Their common complement, the persistent recipient states, has size d−m−1≥d/4. For each fiber j define real populations with prescribed sum s_j: put x_j+64(d−m)/m on the m donor states and x_j−64 on all other states. Round each down and increment sufficiently many noninteger entries by one to achieve the exact integer total s_j (their sum is the integer s_j), giving t_ij. Each rounding error is <1. In particular |t_ij−x_j|<129, t_ij≥z−132>0, and t_ij≤ceil(z+132)=t0.

Write E_ij=P−R_ij. Then

   E_ij=e_j/d−L0(t_ij−x_j)−sum_{j'~j}(t_i,j'−x_j').

At a donor state E_ij<0, and at a recipient E_ij>0, with strict magnitude at least

   63L0−129H−2F/d ≥ (63−129/8−13/16)L0 >46L0>6F,

where F≤(13/8)L0. Also |E_ij|<130F since |t−x|<129 and |e_j|≤2F. By the rank-open fact, donor raw kernels and recipient cokernels have exactly these absolute dimensions and all other kernels/cokernels vanish. No numerical defect issue remains at this initial coordinate split.

## 4. Actual horizontal transport on the Gray path

Across path edge k→k+1 send signed amount −T_k: if positive, move this many scalar units from fiber k's surplus to fiber k+1's recipient, and if negative reverse the roles. Integral amounts follow from e_j being an integer. Each fiber has total incoming plus outgoing amount ≤6F. Sending a unit from donor to recipient increases source signed room by one and decreases target signed room by one. These chosen flows make every fiber net room zero except last fiber M, whose room is Ω.

For each outgoing edge from a fiber j, choose distinct original labels in that fiber's persistent recipient states, all choices distinct across outgoing edges. There are at least

   (d/4)(z−132)≥dz/8≥16F

such labels per fiber, exceeding the required count. Move each chosen original label physically in the single off-axis coordinate in which the two path words differ, toward the coordinate value of the target word. Use a chart motion with that direction and nonzero coefficient.

The derivative of this actual tangent matrix at the coordinate split has the following projection from its full raw kernel to its full cokernel. Raw columns belonging to a moving owner are: its own core tangent in its coordinate word; its d-axis scalar arms at all other states of the same fiber; and its other-axis scalar arms in neighboring fibers at its original persistent-recipient state. Only the d-axis arms can occur in a donor block, since every other original support has that same persistent-recipient state, never a donor in any fiber. The derivative of each d-axis scalar arm is a pure copy of the same q in the corresponding state of the target fiber. Among donor states in the source fiber, precisely one is a recipient in the target (the swapped state); all common donor states map to full target blocks with zero cokernel. Thus each physical mover yields just one useful scalar kernel-to-cokernel outer product: the actual selected incoming scalar coefficient at the unique swapped donor state, times that mover's pure q in the target swapped recipient state. No fictitious matrix entries or other spill survives projection.

At any source donor block these selected incoming original scalars are distinct and their count is ≤6F, smaller than its original surplus. At each target recipient block the corresponding new labels are distinct, originally absent there (their source fiber differs in one off-axis coordinate and their persistent-recipient state differs from the swapped state). Their count ≤6F is smaller than its original room. The rank-open fact proves simultaneously all selected coefficient rows independent and all new pure classes independent. Hence the entire horizontal derivative Hmat has exact rank equal to the total transmitted scalar amount, and its kernel inside the old raw kernel splits into independent word blocks, each defined by vanishing of its selected original coefficient coordinates. Its image likewise splits by the target word; its quotient cokernel consists of recipient quotients by the selected pure probes. These residual spaces have the adjusted signs of room. Strictness is preserved and their dimensions are ≤136F. This exact decomposition, not merely a count, will be consumed by the second transport.

## 5. Actual vertical transport inside each fiber

Now work separately inside each fiber j at the original coordinate split but on the residual kernel and cokernel of Hmat from §4. Donor and recipient signs are still those chosen in §3. Their total signed room is zero for j<M and Ω for j=M. Choose any integral matching between the remaining donor units and recipient units within the fiber, using all units on the smaller side. This is possible since all donor-to-recipient state pairs differ in the one designated d-axis. It gives maximal possible rank for that fiber.

For each donor state i choose as many distinct ORIGINAL incoming scalar labels as matched outgoing units, now from the same state i in neighboring fibers j'~j. These are distinct from the horizontal-deleted original scalar labels at this donor, which all come from the same fiber j in a persistent-recipient state. There are at least

   H (z−132) ≥ H z/2 ≥200F

such labels, strictly greater than the residual demand ≤136F. Assign each selected owner its matching target state i'≠i and move it physically along the designated axis into i'. For a fixed fiber proof use only the chosen vertical owner-direction entries for this fiber. They are distinct physical owner labels within that fixed fiber; choose the rates nonzero on those entries and zero on others.

In this fixed fiber, the only original raw column of such an outside-fiber chosen owner is its one scalar off-axis arm at the donor state i. This column moves into the recipient state i' of the same fiber. The resulting q was originally absent at (i',j), since the actual source differs both in designated state and one off-axis coordinate. It also differs from all horizontal inserted labels at that block, since its original state is a donor in this fiber, while all horizontal movers are in persistent recipients (an original donor state here is never persistent recipient). Chosen labels across this fixed fiber's donor states are distinct. The old rank-open fact therefore shows, jointly with the horizontal deletions and insertions, that all the needed residual source coefficients and residual target pure probes are independent. Equivalently the selected original vertical coefficient functionals are independent on ker Hmat (joint independence of horizontal and vertical coefficient coordinates), and target probes independent modulo im Hmat. This gives maximal rank of the projected vertical derivative on the fixed fiber.

For different fibers the same original label can be used for separate local witnesses. There is no assumption that its rates may differ in the final global tuple. The genuine designated-axis vertical motion preserves all other-axis word indices for every original raw column: own core columns and off-axis scalar arms keep their off-axis word; the designated-axis scalar arms are unchanged in the chosen affine chart. Thus after projection to the original block kernel/cokernel, all vertical entries stay within their fiber. The residual word splitting from §4 makes the induced derivative on ker Hmat to coker Hmat fiber block-diagonal. For a fixed fiber, the above physical witness proves a maximal-rank minor which is a nonzero polynomial in the SAME global actual vertical rate coordinates. Finite intersections of these nonempty opens on the irreducible space of actual vertical rates are nonempty. The generic core pure label opens from §2 are likewise simultaneous (fix a tuple satisfying all the finite rank conditions first). The horizontal owner labels and all possibly selected vertical owner labels are disjoint because horizontal owners have persistent-recipient states, while vertical owners have donor states in a fiber. There is no shared-rate problem or artificial extra label.

Consequently there is one actual vertical derivative Vmat whose restriction/projection on the residual spaces of Hmat has maximal global rank: all fibers except M are square and filled exactly, while the last has signed difference Ω and is injective if Ω≥0 or onto if Ω≤0.

## 6. Two honest Schur steps

For finite-dimensional linear maps, if A has rank a and the map induced by B from ker A to coker A has rank b, then A+εB has rank at least a+b for generic ε: choose a rank-a pivot minor and a rank-b projected minor, eliminate the pivot over the Laurent/power series field, and the leading first-order residual minor is nonzero. This elementary statement holds also for a curve A+εB+O(ε²).

Apply it first to Hmat and Vmat between the original entire raw kernel and original cokernel. Section 5 implies Hmat+ε Vmat has maximal possible rank there. Fix a suitable finite nonzero complex ε. Now physically move the actual original owners with tangent directions equal to horizontal directions plus ε times the designated-axis vertical directions. These are honest chart motions of actual pure Segre labels; the original ordinary tangent matrix has derivative projecting to exactly Hmat+εVmat (the tangent-frame chart described in §2). Apply the same Schur step at the original ordinary matrix with parameter τ for this actual simultaneous movement. Its rank becomes min(pF,dMP). Rank-open nonempty means the generic ordinary rank is that number. This proves the assertion for both exact adjacent p. Deleting ordinary labels below the floor and adding above the ceil proves the all-rank statement, including r=0. No mixed auxiliary assumption, generic arbitrary Hom substitution, or numerical proof is involved.

## 7. Explicit broad unconditional wide-aspect intervals

Fix ANY list of k≥1 actual further widths c_j≥2 with H=sum(c_j−1)≥2400, M=product c_j. Let integers B≥A≥10000(MH+H+1) be arbitrary. Write N=AB and Lc=A+B−2. Choose integers C,d **independently anywhere in the full intervals**

   N−Lc≤C≤2N,      2Lc≤d≤3Lc.

Then the actual Segre of widths (A,B,C,d,c1,...,ck) has the expected ordinary affine secant dimension at every rank. This is an unrestricted integer interval in each of C,d for each arbitrary pair A,B, not a constructed residue subsequence.

Proof of core input: for the actual core (A,B,C), take t≤min(C,N−Lc) generic pure A×B labels q_i and independent third-axis vectors. Let S be their span, dimension t. On every chosen third-axis slice the contribution of own A×B tangent modulo S has dimension Lc: the tangent to the A×B Segre at q_i has dimension Lc+1; the remaining t−1 generic pure labels are independent modulo it because t−1≤N−Lc−1. Their pure tensors span the quotient, proving the necessary rank-open conditions, simultaneously for all i. The full affine tangent span is S⊗C^C plus these Lc-dimensional contributions in the selected distinct slices, of rank t(C+Lc). Thus actual ordinary lower independence holds for all t≤min(C,N−Lc), without a named unresolved H3/AOP input.

Check numerical guards exactly. N/Lc≥A/2 and N≥2AH≥16H and N≥32Lc, hence N≥16(Lc+H). Also Lc≥A−1≫396. Let F0=C+Lc≥N, L0=F0−1, F=C+Lc+d−1+H≤2N+4Lc+H≤(9/4)N<3N. We have C≥15N/16, z=NC/F≥(5/12)N; sharper, F=C+Lc+d−1+H≤C+N/4 and C≥15N/16, hence z≥(15/19)N>N/2. Therefore H z≥1200N≥400F; d≥2Lc≥768 yields d z≥384N≥128F. Similarly z≥264, H≤L0/8, d≤3Lc≤L0/2, MH≤F, d≥4, all using the stated A bound. Finally

   N−z = N(Lc+d−1+H)/F ≥ N·3Lc/((9/4)N)=4Lc/3,

because d≥2Lc and H≥1. As Lc≥396, z+132≤N−Lc, and ceil(z+132)≤N−Lc since the right endpoint is integral. The core lower provider just proved applies. The theorem establishes all ordinary ranks.

The new format uses actual factors, arbitrary k, and unbounded B/A (no ratio cap); for fixed extra list, Q/F³=(d M N C)/F³≤(3Lc M N)/(C+Lc)^2≤3M Lc/N, tending to zero as A→∞ uniformly B≥A. Thus the family is not a consequence of the existing symmetric cubic-product guard Q≥5F³. For k=1 parts may overlap other two-axis induction; the claim is the arbitrary actual Gray-fiber theorem and the stated unconditional intervals, not novelty for each individual format.

## Boundaries

The theorem needs actual core ordinary independence at the precise t0 and all stated inequalities; it does not address failed-density, small H, primitive high occupancy, or unbalanced defective outer formats outside the guards. Its role is an actual arbitrary-factor induction consumer with all residues, not a full classification or a universal AOP proof. H3 is untouched. Independent peer audit pending.
