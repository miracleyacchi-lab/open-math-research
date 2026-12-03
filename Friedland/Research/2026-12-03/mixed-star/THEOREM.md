# Two-way star-bin splitting: arbitrary positive splits and a perfect band

2026-12-03. Continuation of the local manuscript `FRIEDLAND_MIXED_PAIR_DEGENERATION_20261203.zip`, whose THEOREM.md and elimination code were inspected in this run. No GitHub communication. The proofs below are for explicit sufficient conditions, not the unrestricted Friedland conjecture. No claim of novelty relative to the literature or all older branches.

## 1. Setup and exact scope

Over C take a,b,c>=3, c<=r<=ab-a-b+2. For general marked pairs (x_i,y_i), let V be the annihilator of the r rank-one evaluations, D=ab-r, s=a+b-2, and N_i the subspace of V annihilating x_i and y_i in the two contraction directions. Partition the r labels into c nonempty groups G_h of sizes m_h<=min(a,b). Set

    Q(m)=(a-m)(b-m)-(r-m),  W_h=intersection_{i in G_h} N_i.

Assume Q(m_h)>=0 for all groups. The generic dimensions are dim V=D and dim W_h=Q(m_h)=delta_h. Indeed, quotienting by the independently marked row and column spans leaves (a-m_h)(b-m_h) coordinates; the other r-m_h rank-one evaluations can attain independent rows by specializing to distinct coordinate cells. A generic rank-one evaluation extends any proper row span because the span of all rank-one evaluations is the full matrix dual.

At z_i=e_h for i in G_h, the reduced dual tangent equations have unknowns (H_1,...,H_c) in V^c and require H_h in W_h. This reduction removes rc independent scalar equations H_h(x_i,y_i)=0. For i,j in the same group, the two contractions corresponding to H(x_i,y_j), respectively H(x_j,y_i), give genuine left relations of the reduced initial matrix, since each is evaluated at both i and j with identical third factors. With z_i=e_h+epsilon*theta_i their projected derivative on the initial kernel has rows

    sum_t (theta_i,t-theta_j,t) H_t(x_i,y_j),
    sum_t (theta_i,t-theta_j,t) H_t(x_j,y_i).

Only the fact that these are left relations is needed. Injectivity of their combined action on the initial right kernel implies full column rank after perturbation: if a Laurent-series kernel vector existed over C((epsilon)), scale it to have nonzero constant coefficient H0. The coefficient of epsilon after left relations is the projected derivative applied to H0, a contradiction. Thus some actual factor choice has full differential rank. Dominance in characteristic zero and constructibility give generic rank <=r. The usual parameter-count lower bound gives equality when r is the expected ceiling.

## 2. Arbitrary two-way splitting theorem (gauge bins)

Order each group. A bin rooted at label i consists of the two directed cross rows for each of the k labels later than i in its group; capacity 2k. An ordinary bin is sent to a single receiver different from its source. A mixed bin sends to a pair of distinct receiver groups h,t, neither its source. There is at most one mixed bin per source; the mixed receiver pairs are disjoint. No ordinary bin from the mixed source or the other member of the receiver pair is assigned to either mixed receiver. Other bins in the mixed source can be assigned to receivers outside the pair. Unused bins are allowed.

For a nonmixed receiver require at least delta_h ordinary rows, and assume its contributing source suffixes can be placed in pairwise cell-disjoint coordinate squares in the quotient rectangle (a-m_h) by (b-m_h). For a mixed pair, assume the numbers of ordinary rows are delta_h-p and delta_t-q, with p,q positive, p+q=2k. Write

    A=floor(p/2), B=floor(q/2), C=p mod 2=q mod 2 in {0,1};
    A+B+C=k; L_h=max(A+C, 2 if A>0 else 0);
    L_t=max(B+C, 2 if B>0 else 0).

Here L_h counts OTHER receiver t marks needed in h's local witness, and L_t counts h marks in t's local witness. Require

    m_t>=L_h, m_h>=L_t,
    a-m_h>=max(L_h+1, 3 if C=1 else 2),
    a-m_t>=max(L_t+1, 3 if C=1 else 2),
    b-m_h>=L_h+2, b-m_t>=L_t+2.

For each mixed receiver h (respectively t), assume its ordinary source suffixes can be placed in cell-disjoint coordinate squares in the quotient rectangle with L_h+2 (respectively L_t+2) columns removed. A suffix starts at the earliest ordinary bin from that source assigned to this receiver. The total label sets must exist within the r given labels. These are conservative sufficient conditions, not necessary ones. The short-axis packing conditions may also be imposed after exchanging axes, but no such extension is needed here. In particular the k=1 case does not replace all weaker hypotheses of the previous mixed-pair theorem.

**Conclusion.** Under these hypotheses all receivers can be made injective simultaneously after the projected first variation. Thus grank_C(a,b,c)<=r. No divisibility assumption on r is imposed. This replaces the restriction to capacity-two mixed bins in the earlier mixed-pair theorem by arbitrary two-way positive splits under the stated geometry.

### 2.1 The degeneration for one mixed star

Denote the root by i and its k later labels by j. Fix the marked factors of the two receivers as free parameters. For A leaves (both rows destined for h), choose two distinct labels P_j,Q_j in the selected L_h marks of t and put

    x_j(e)=x_{P_j}+e*u_j, y_j(e)=y_{Q_j}+e*v_j.

Use distinct Q_j for all A leaves, and distinct P_j for A leaves. Concretely enumerate t's selected markers 0,...,L_h-1 and set Q_j=j, P_j=(j+1) mod L_h. If C=1 reserve marker A as the additional Q for the split leaf. For B leaves (both rows destined for t), use two distinct markers in h, with P_j=j, Q_j=(j+1) mod L_t. If C=1 reserve marker B as the P for the split leaf. The split leaf, when present, has x_j(e)=x_P+e*u_j with P in h and y_j(e)=y_Q+e*v_j with Q in t. The root factors and all u_j,v_j are free parameters. All other factors are free except for these specified dependences. In particular no ordinary row assigned to either mixed receiver uses this mixed donor, and no ordinary row uses the other receiver's marks.

On the h quotient, every own-marker leading factor is identically zero. Divide each leaf's scalar diagonal row by e^d, where d is the number (0,1,2) of its factors based on h's marks. This gives a polynomial row, because the vanished leading factors are exactly zero in the quotient for all e. At e=0 the row is the evaluation on the remaining other-marker leading factor or the corresponding free direction(s). Normalize t's scalar rows analogously. This is essential: merely replacing actual donor vectors by coincident markers without dividing rows would lose constraints. For e!=0 the normalized systems describe precisely the original residual spaces.

At e=0, A leaves have both cross evaluations zero on t; B leaves have both zero on h; the split leaf has H_t(x_i,y_j)=0 and H_h(x_j,y_i)=0. There are p assigned rows on h and q on t. It remains to show that each receiver's normalized scalar and ordinary rows, together with its assigned cross rows, are independent in its quotient. We construct these two rank witnesses separately in the SAME free parameter space of the path.

### 2.2 Coordinate rank witness for h

In the h quotient, reserve columns f_0,f_1,...,f_{L_h},f_extra. Assign the root factors e_0,f_0. Assign the selected t markers e_j,f_j, j=1,...,L_h. The assumed row dimensions allow this. All their original diagonal rows and the root diagonal are distinct cells. The ordinary source suffix squares are placed in the remaining columns; their diagonals and selected cross rows are distinct cells by the packing condition. Each A leaf has a normalized diagonal at (P_j,Q_j) in the selected-marker rectangle, a nondiagonal cell since P_j!=Q_j; these are distinct. Its two assigned cross rows are cells (0,Q_j),(P_j,0). They are distinct across leaves and from all diagonals. For the split leaf, if present, its assigned cross is (0,Q) with Q a marker column not among the A leaves' Q_j. Its normalized diagonal is (w,Q), where u_j projects to e_w with w different from 0 and Q; this is possible by a-m_h>=3 and does not collide with other marked or leaf cells. Each B leaf has both factors based on h marks; its normalized scalar row is the free rank-one evaluation (u_j,v_j) in this quotient. It imposes no assigned cross row on h.

All remaining scalar evaluations (including those B-leaf normalized rows and unselected other-receiver marks) can be chosen freely in the quotient. Since the total number of required scalar+ordinary+assigned rows is

    r-m_h + (delta_h-p)+p = (a-m_h)(b-m_h),

extend the already distinct cell evaluations to a basis by choosing the remaining free rank-one evaluations in unused cells. This is a valid specialization of the common free parameters; independence of all original receiver marks can be ensured by taking them as coordinate marks before quotienting. Unused components in their spans do not affect the quotient. This witnesses full augmented rank for h.

### 2.3 Coordinate rank witness for t

Use its own quotient; the other selected h marks are e_j,f_j, the root e_0,f_0, and the same kind of reserved columns. For B leaves the designated P_j are distinct and the Q_j are their cyclic successors. The normalized diagonals (P_j,Q_j), assigned cells (0,Q_j),(P_j,0) and original marker diagonals are distinct. For the split leaf P is a new marker row, the assigned cell is (P,0), and the normalized diagonal is (P,f_extra) by choosing the free direction v_j in the extra column. The A leaves have two free normalized factors in this quotient. Ordinary squares use unreserved columns, and the remaining free rows complete the ambient basis exactly as before. Hence t's augmented rank condition also has a witness in the same free parameter space, without needing the witnesses to coincide.

### 2.4 Simultaneous nonzero minors and lifting

The two augmented rank conditions at e=0 are nonempty Zariski open conditions on the free parameters (restrict to the open where own markers are independent; quotient matrices can be expressed using rational bases on minor charts). Equivalently add full contraction rows to the ambient bilinear coordinate matrix and use rank minors; normalization can be performed after passing to the quotient. The parameter space is irreducible, so their intersection is nonempty. At this common point, removing the p or q assigned rows from each independent augmented system leaves residual dimension p or q. Choose bases of these kernels regular near e=0 by solving a nonzero pivot minor. In the limiting mixed matrix the off-target blocks are zero and both diagonal blocks are invertible, by the two augmented rank statements. Its determinant is nonzero. Hence the mixed condition holds for some actual e!=0 and is a nonempty open condition on the original unrestricted marked pairs. This does not assert independence of arbitrary subspaces. It proves nonzero minors using actual rank-one factors and exact normalization of their scalar constraints.

For an ordinary receiver, packing its source suffixes in coordinate squares and extending unused scalar evaluations proves ordinary full rank by the same coordinate argument (no degeneration needed). All receiver rank conditions, including each disjoint mixed pair, and the generic group-kernel dimensions hold simultaneously on a nonempty open subset of the original common affine factor space. Choose factors there. Assign theta_i=tau^j times its destination coordinate, or the sum of two destination coordinates for a mixed bin, for position j within its source. Divide the two cross rows for the earlier label in each pair by tau^j. At tau=0 all later-label contributions vanish. The resulting leading matrix is a direct sum of ordinary-receiver matrices and disjoint mixed-pair matrices, hence injective. A nonzero minor persists for some tau!=0. Now use the epsilon tangent argument of section 1. This combines ALL groups in one configuration; it is not an assumption of simultaneous independently chosen factors.

## 3. Full perfect band using capacity-four bins split 1+3

Assume a>=8, b>=a+4, s=a+b-2 odd, r=(a-3)(b-3)=3(s-1)l with l a positive integer, c=ls and b<=c<=(a-1)(b-1). Then

    grank_C(a,b,c)=r.

Proof: D=3(s-1), so rs=cD; Q(2)=s-1, Q(3)=3. Set d=3l and T=(s-3)l. Use d double groups and T triple groups. Their counts are c and their points number r; T is even. Each double offers one capacity-two bin; each triple offers a four-bin and a two-bin. Let u=(s-3)/2, so T/2=ul. Partition triple receivers into T/2 pairs (h_j,t_j), with T/2>=2. For each pair, the four-bin from h_(j+1) (cyclic indexing) is mixed 1+3 into (h_j,t_j), and the two-bin from t_(j+1) is ordinary to h_j. This avoids self, the paired receiver's own ordinary rows and the same mixed source's ordinary rows. Thus h_j receives 2+1=3 rows and t_j receives 3. The mixed star hypotheses hold: k=2,A=0,B=1,C=1,L_h=1,L_t=2, each receiver size 3, a-3>=5. The one ordinary source suffix of h_j is size 2, fitting within b-3-3 columns; t_j has no ordinary sources. The selected marker counts fit. All mixed pairs are disjoint.

Send each double's two-bin to the next double cyclically. The remaining four-bins are those of the t_j, the remaining two-bins those of the h_j; there are ul of each. For each double receiver i choose an integer x_i equal to floor(u/3) or ceil(u/3) so that sum x_i=ul over 3l receivers (use u mod 3 larger choices in every block of 3). Give it x_i four-bins and y_i=u-2x_i two-bins from these respective pools. y_i>=0 since u>=8 and ceil(u/3)<=u/2; sum y_i=3lu-2lu=lu. All pools are exhausted, and no self or repeated source occurs. The total received is 2+4x_i+2y_i=2+2u=s-1. The required ordinary source squares have sizes 3 for the four-bins and 2 for the two-bins (including the cyclic double). Their total width if arranged side by side is 3x_i+2(y_i+1)=s-1-x_i<=s-1. Pack into two horizontal strips of height 3 by placing each square in the currently shorter strip. The lengths differ by at most 3 by induction, and each final length is at most (s-1+3)/2=(a+b)/2<=b-2. The quotient height a-2>=6 permits both strips. Therefore every ordinary receiver packing condition holds. Section 2 proves full differential rank, and rs=cD proves equality with the expected lower bound. This proof genuinely uses 1+3 splits of four-bins, whereas the previous mixed-pair theorem allowed splitting only the two-bin. Other proof methods may cover this band; no novelty claim.

An explicit unlimited subfamily, for every integer l>=2, is

    a=3l+4, b=9l^2+12l+3, s=9l^2+15l+5,
    c=ls, r=3l(s-1).

Indeed (a-3)(b-3)=r, s is odd since l(3l+5) is even, b>=a+4, c>=b, and c<=r<(a-1)(b-1). The first example here is (10,63,142;r420). Other examples of the general band include (8,15,21;r60) and (12,27,74;r216).

## 4. Limitations and verification record

The arbitrary two-way split is NOT a universal routing theorem. It assumes a gauge-only grouping, disjoint mixed receiver pairs, no conflicting ordinary bins from the mixed source or partner receiver, marker availability, and packing. We have not shown every critical format admits such a plan. A single bin interacting with three or more receivers, repeated mixed links at a receiver, and nongauge excess rows need more work. The perfect-band result does not imply the unrestricted conjecture. No new external literature review was performed; the original source is Friedland, arXiv:0805.3777, with the tangent induction context of Abo–Ottaviani–Peterson, arXiv:math/0607191. Earlier local proof packages contain the gauge setup and lower-capacity split. They are not assumed to supply this proof's new marker construction.

Executed verify.py local: 24 format/split/prime combinations, k=2..5, including 1+7 and 3+7. Every normalized limiting matrix was full rank with exactly zero off-target entries; epsilon=1,2,3 all succeeded (72 nonzero-parameter trials). The initial run failed because the B-leaf and split leaf reused a projected x marker; corrected the orientation of the marker pairs, preserving initial log. This is not a claimed counterexample to the corrected theorem. Executed verify.py global: (8,15,21;r60) and (12,27,74;r216) at each of GF(1009),GF(1013), both leading and actual projected derivative ranks 114/114 and 420/420 respectively. Saved literal X,Y,Z0,Z1. Direct original Jacobians for (8,15,21) at epsilon=1 had rank2520/2520 at both primes. Independent replay.py completed all four projected certificates by independently rebuilding quotient kernels and unscaled derivative relations with distinct elimination code. Its original dense matrix replay timed out (not counted as accepted); direct original checks from base.py are separate. Arithmetic program checked all 58 plans in 8<=a<=50, a+4<=b<=500 satisfying the band's conditions, and 10000 explicit subfamily arithmetic cases l=2..10001. These are regression tests, not the general proof or new solved-problem counts. Finite-field certificates lift to complex full-rank witnesses by integer polynomial minors. The algebraic proof does not extrapolate from tests.

Lean helper candidate MixedStar.lean concerns actual bilinear normalization, block kernel criterion, and arithmetic identities; the open-set/geometry proof is not fully formalized. No official parent type or local pinned checker was available in this runtime. check_lean.sh is for an existing compatible local Mathlib project, performs no downloads; execution failed because lake is absent. No Lean kernel acceptance or official submission is asserted. Files, actual logs and checksums are provided for UCRT64 verification.
