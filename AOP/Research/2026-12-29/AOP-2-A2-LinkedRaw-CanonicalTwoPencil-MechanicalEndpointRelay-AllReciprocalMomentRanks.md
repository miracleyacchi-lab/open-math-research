# Canonical two-pencil mechanical endpoint relay: exact all-reciprocal moment rank with one selected free coordinate per right block

New exact abstract moment lemma, independently review before promotion. It removes the reciprocal cone gap from AOP-2-A2-LinkedRaw-CanonicalTwoPencilEndpointBridge-ExactLinearAlgebraCandidate.md §1, by a genuine finite polynomial/tensor matrix calculation with one free M3 input coordinate per ALL right chains. It is not yet a complete actual A2 tangent proof: actual constrained short evaluation/root incidence, M3 freedom on this selected coordinate subspace, and joint physical high scalar/literal rank remain distinct obligations. No independent full triple raw maps are inferred (indeed A=2 reserve-zero generic triple has fixed 3g shortage).

## 1. Exact abstract statement

Take E,w,h,z with 0<E<w,0<h<z. Set T=w−E,U=z−h. Suppose E/T and h/U are in a common interval [k,k+1] for an integer k≥2. Write
    R1=E−kT, R0=T−R1,
    S1=h−kU, S0=U−S1.
All integers nonnegative. Right maps M1,M2:C^E→C^w are direct sums of T tall chains of lengths p=k (R0) or p=k+1 (R1), each on p input and p+1 output coordinates:
    M1(x)=(x_1,...,x_p,0), M2(x)=(0,x_1,...,x_p).
Choose left B1,B2:C^z→C^h as direct sum of U wide chains q=k (S0) or q=k+1 (S1), q output positions and q+1 source positions, so target i sees M1 G_i+M2 G_(i+1). Put
    W0=B1⊗M1+B2⊗M2.
Fix S⊂C^E coordinate span of exactly one selected coordinate in each right chain:
    short p=k: e_p,
    long p=k+1: e_(p−1).
Thus dim S=T.

For arbitrary sufficiently generic M3|S, regardless of its other columns, there are B1,B2,B3 with W=B1⊗M1+B2⊗M2+B3⊗M3 of full expected rank min(zE,hw), *provided the uncontrolled columns of M3 do not enter the applied B3 perturbation on the relevant Schur relay* as specified below. In particular the result is unconditional for M3 supported on S, and for generic M3 in any linear/affine completion family admitting this witness or preserving the exact clean relay. The latter caveat is essential: B3⊗M3 ordinarily acts on every right coordinate, so freedom on S alone does not justify discarding other columns. The proof first gives full exact relay at M3 supported on S; §5 identifies the specific obstruction to arbitrary complement columns and the next physical requirement. This deliberately separates this from the stronger, not-yet-proved A2 constrained completion assertion.

If all right chain lengths are ≥ all left lengths, or vice versa, baseline W0 already has maximal rank. Thus when ratios differ by O(1/E) in a compact λ>1, possibly straddling a nearby integer, the only mixed case needs common adjacent lengths k,k+1; disjoint ordered intervals need no M3.

## 2. Exact diagonal chain equations and selected endpoint properties

On one left/right pair of chain lengths q,p, write input x_(i,j), 1≤i≤q+1,1≤j≤p, output y_(i,j),1≤i≤q,1≤j≤p+1. Then
    y_(i,j)=x_(i,j)+x_(i+1,j−1)
with all out-of-range x zero. This decomposes by d=i+j, since both terms use that same sum. Along each diagonal its scalar path bidiagonal equation has full minimum rank (one can eliminate from an end); total kernel max(p−q,0) and coker max(q−p,0), as in prior exact chain source. More explicitly d ranges 2..p+q+1; input i in [max(1,d−p),min(q+1,d−1)], output i in [max(1,d−p−1),min(q,d−1)], and output recurrence y_i=x_i+x_(i+1) on that interval. Equal counts have one endpoint constrained to zero and a square invertible bidiagonal chain; counts differing by one produce the usual unique free alternating vector or one alternating output relation. The count difference by diagonal gives p−q kernel excess when p>q and never opposite defect; q−p coker opposite. For adjacent p,q types, only one exceptional diagonal arises.

Specify selected left source index
    q=k: i_*=2,
    q=k+1: i_*=3,
and selected right j_* as above. Always use perturbation input selected x_(i_*,j_*), and target output exactly y_(1,p+1), whose diagonal d=p+2. These positions within ranges since k≥2. Four actual block types:
- Surplus q=k,p=k+1: free diagonal d=p+1, unique kernel x_i alternating (i=1..p) along it. Selected source2 and right e_(p−1) lies on this diagonal and its value is an arbitrary free scalar. Incoming perturbation (1,p+1) lies instead at d=p+2; this has x_i i2..p and y_i i1..p−1, square invertible. It neither imposes a consistency requirement nor affects the free selected endpoint. All other equations are solvable.
- Equal short q=p=k: d=p+2 has x_i i2..p+1,y_i i1..p, square invertible. With only distinguished incoming output, x2=y1, x3=−x2 etc; selected source2 right e_p gives x2=y1, nonzero scalar response. All other input diagonals zero in homogeneous perturbed equations.
- Equal long q=p=k+1: same square equation at d=p+2, selected source3 right e_(p−1) gives x3=−y1, nonzero scalar response.
- Deficit q=k+1,p=k: d=p+2 has x_i i2..p+1,y_i i1..p+1, one coker alternating relation with coefficient1 at y1. Distinguished incoming output must vanish. Selected source3 and right e_p lies on different diagonal d=p+3; this is injective with no forcing and therefore that selected endpoint is zero. All other diagonals zero when incoming consistency holds.

These are exact at finite perturbation, not first-order asymptotics.

## 3. Product relay and mechanical circular words

Let left chain indices be i mod U, right j mod T. Order their types by periodic balanced binary words:
    a_i=floor((i+1) S1/U)−floor(i S1/U),
    b_j=floor((j+1) R1/T)−floor(j R1/T).
Exactly S1 left-long and R1 right-long. Their physical order is arbitrary before canonical basis placement. Define B3 sending the selected left source coordinate of chain i to the first target coordinate of chain i+1, zero on all other left coords. Define M3 on S sending the selected right coordinate of chain j to last output coordinate of chain j+1, zero on RS in this exact abstract witness. Scale perturbation by scalar ε (in B3, nonzero small). The extra map is precisely one scalar edge from selected input of each cell (i,j) to distinguished incoming output of successor (i+1,j+1). This is product of the actual two linear maps, not independently assigned cell edges.

Each orbit under permutation (i,j)→(i+1,j+1) is a directed cycle. From §2, solving W homogeneous:
- at a surplus a=0,b=1 its selected endpoint is independently free, incoming can be solved in a different diagonal;
- at square a=b its selected endpoint is ±ε times predecessor selected endpoint;
- at deficit a=1,b=0 predecessor selected endpoint must be zero, and its own selected endpoint is zero.
No other degrees of freedom. For an all-square cycle length L, selected value equals ±ε^L times itself, hence vanishes for sufficiently small nonzero ε (e.g. 0<|ε|<1). On a cycle containing mismatches, every arc from surplus through only square cells to next deficit imposes one independent zero condition on that surplus variable with coefficient ±ε^s≠0. Every arc ending at another surplus imposes no condition. An arc starting deficit sends zero. Thus kernel dimension is number of surplus cells minus number of consecutive-mismatch arcs surplus→deficit. This remains exact for all 0<|ε|<1.

To see it yields full rank, note for any interval of N consecutive steps from any orbit location,
    floor(N ρ_a) ≤ sum a ≤ ceil(N ρ_a),
    floor(N ρ_b) ≤ sum b ≤ ceil(N ρ_b),
where ρ_a=S1/U, ρ_b=R1/T; telescoping the defining floors proves the bounds even with wrap and multiple cycles. If zE−hw=UE−hT=U R1−S1 T≥0, then ρ_b≥ρ_a. Hence sum(b−a)≥−1 on EVERY such interval. Two deficits separated by squares with no surplus would give ≤−2 on their inclusive interval, impossible. Each deficit therefore has previous mismatch a surplus on its orbit (otherwise repeat orbit and get two consecutive deficits). Every deficit has a distinct predecessor surplus, so number independent imposed conditions exactly #deficits. Homogeneous kernel dimension S0 R1−S1 R0=zE−hw, giving row-full. For zE−hw≤0, ρ_b≤ρ_a, reverse inequality sum(b−a)≤1. No two consecutive surplus mismatches; every surplus followed by a deficit before another surplus. Thus all surplus variables killed, homogeneous kernel zero, column-full. At equality either argument fits. No reciprocal fraction/cone lower bound, including extremely rare long or short blocks.

## 4. Same right witness for active and first-deletion ranks

For actual A2 compact λ>1, E,w grow, z_A=ceil(hw/E), so z_A E−hw∈[0,E), while replacing z_A by z_A−1 gives negative of magnitude≤E. Both h/(z−h) differ from E/(w−E) by at most E/[(z−h)(w−E)]=O(1/E) on compact λ. For λ<1.5 (or near actual linked boundary), floor k≥2. If the two ratios lie in same adjacent interval, use exact relay. If straddling a neighboring integer, all p≥all q or all p≤all q and W0 already rank max. For noninteger right ratio its right chain order, selected S and cyclic M3 witness depend ONLY E,w, not left h,z; left types and B3 computed from that pair. Both active and first-deletion sizes can thus use the same right witness; for any one with ordered lengths no M3 needed. Nonzero moment minors on open B1,B2,B3 space for fixed right M maps meet for z_A and restriction to first z_A−1 (extend B columns for deletion witness), giving actual full-row W_A and injective first donor deletion if this abstract witness is admissible for the actual constrained right maps.

## 5. Precise unresolved physical/complement issue

The exact relay above uses M3 zero outside S, a property that *does not follow merely from M3|S being freely assignable*. The source previously suggested freedom on selected endpoint columns suffices for first-order cross rank when B3 only sees a surplus boundary; in the new multiple relay iterations, W0 inverse in square cells generally has several nonzero right coordinates, and M3 on unselected ones would feed other cells/diagonals. It is therefore necessary either to realize M3 supported on S in the actual linked raw incidence, or to show that the desired clean relay is obtained as a normalized finite perturbation, or prove moment rank in an arbitrary affine completion by controlling its other column images along the chain elimination. A generic affine M3 completion having arbitrary restriction on S is NOT enough without such proof: those other columns could realize cancellations. This is a genuine open condition, not omitted.

Potential physical route: actual A2 short relation H=K−2f, E=K−g, T=w−E=f+g; H+T≤E for f≥2g, so one endpoint per all right blocks fits dimension. The exact actual constrained short eval arrays may yield relation span V3 disjoint S and M3|S free but M3 prescribed on V3 (nonzero). Need exploit permitted M3 perturbation relative to this forced part: write M3=M3^fixed+L π with π killing V3 and invertible on S, and arrange baseline W0 chains or ordered pole scaling so clean relay uses effective π and kills forced pollution. Alternatively choose V3 supported in complementary coordinates and fixed M3 outputs in unselected diagonal channels whose feedback never competes. Neither claim is proved here. Joint actual high scalar generic X/literal rank also remains required; common arbitrary moment active projection is not inferred solely from the abstract witness. No new full A2/Segre theorem asserted.
