# Arbitrary H projected packets from a second-order physical graph

This is a new exact projected-rank theorem. It removes the divisibility H=B g from the previous mixed-radix cyclic queue source throughout the natural range of the selected doubled coordinate subproduct. It does not supply an old pure tangent seed in the unsolved proportional aspect interior, and does not assert whole AOP. Work over C.

## 1. Statement, scope and easy range

Let W be a product of finite-dimensional complex vector spaces of ambient dimension M. Suppose it has a selected actual doubled coordinate subproduct with q_0 half-words as in AOP-Certificate-MixedRadix-Cyclic-Graph-VariableChain-Physical-Quotient.md, q_0≥2. Thus two parallel coordinate blocks in one physical factor share the same half-word digit coordinates, and all the selected half-word labels admit the pure mixed-radix moment curve. Let A dimension n≥1, and let
   1≤H≤(q_0−1)n,    R=(M−1)n−H.
For every m≥1 and α≥0, there exist R independent genuine pure W×A radial marks and α genuine W×D_0 pure labels, where D_0 has dimension m, such that the projected rank of their A-fibers in Q⊗D_0, Q=(W⊗A)/(old radial span), is exactly
   min(α n,m(n+H)).
In particular dim Q=n+H. This is a common nonempty rank-open in actual old and new mark coordinates.

If H≤n, take B=1, g=H in the already established variable-chain cyclic queue theorem AOP-Certificate-MixedRadix-VariableChain-ArbitraryPacket-Exact-CyclicQueue.md. If H is a multiple of n, take B=H/n, g=n there. The remaining case is n<H<(q_0−1)n with H/n not integral. Put
   B=ceil(H/n)≥2, q=B+1≤q_0,
   k=Bn−H,  1≤k≤n−1.
We prove this case by one A basis coordinate per chain, with k short row groups and n−k long row groups.

## 2. Genuine weighted cyclic graph and deleted rows

Retain the first q half-words (old indices 0,...,q−1), kill all other physical words tensored with the A basis. Rotate to order old1,old2,...,old(q−1),old0 as before, giving labels E_z,e_z, 0≤z≤B. For parameter ε≠0, *scale both endpoint labels at new index B by ε*. These are still actual pure coordinates; this scaling is essential for the weighted cyclic eigenvectors below. Write the scaled labels as E'_z,e'_z, with prime having no effect for z<B. Let T_ε be the weighted cyclic shift on their abstract common half-word coordinates u'_z:
    T_ε u'_z=u'_{z+1} for z<B, T_ε u'_B=ε u'_0.

Its eigenvalues τ satisfy τ^q=ε, all distinct. An eigenvector ∑_{z=0}^B τ^{-z}u'_z is the projection of a genuine physical pure moment word. In the old index coordinates its coefficient at old0 is ε τ^{-B}=τ, and its coefficient at old i (1≤i<q) is τ^{-(i−1)}=τ·τ^{-i}. Thus all are a common scalar times the full actual mixed-radix pure word with coordinate τ^{-old_i}. Discarded coordinates are already killed. This works for arbitrary q≤q_0, not just factorizable q.

Let D_1 be any invertible diagonalizable operator on A; its choice will be specified in §5. The paired graph operator is
    G_ε = T_ε⊗D_1 + κ T_ε^2⊗D_1^2
for an auxiliary complex parameter κ. The two terms have a common eigenbasis: the above pure W-half eigenvectors and actual arbitrary A eigenvectors of D_1. For eigenvalues τ,δ use the genuine old radial mark
    (e(v_full)−(τδ+κτ²δ²) E(v_full)) ⊗ a.
This is pure because only the paired selector coordinate in one physical factor changes. Modulo the killed outside words, these qn marks are the graph of G_ε, independent by their e components. No additional chain relations are needed (each A coordinate is one chain). The surviving quotient is ⊕_ν C[x]_{≤B}, with E'_z⊗a_ν mapped to x^z in A-coordinate ν and e'_z projection given by G_ε.

Now on exactly k chosen A coordinates, called short, additionally kill the one old genuine pure mark E'_1⊗a_ν. These k marks project to distinct basis entries and are independent of each other and of all prior marks. On each short group the degree-1 coordinate is removed; each long group retains every degree. The exact total old radial count is
   (M−2q)n+qn+k=(M−q)n+k=(M−1)n−H.
This gives quotient dimension qn−k=n+H. In particular this modification is by independent actual radial marks, not by a freely chosen projected subspace.

The projection formulas are polynomial in ε,κ in the scaled abstract basis. We will temporarily compute at ε=0, where T_0 is the ordinary nilpotent forward shift. We do not claim physical graph points at ε=0. After proving a nonzero projected rank minor at ε=0 for some nonzero κ, the polynomial matrix in this basis has the same rank for some ε≠0. At those values the graph eigenbasis and every scaled endpoint are genuine as proved above. This is an algebraic specialization in explicitly moving coordinates, not use of a nonphysical point as a witness.

## 3. Private binomials and exact Fourier coordinates

If α≤m use separate D_0 basis slots and label E'_0; each A-fiber projects injectively even after the k degree-1 deletions, so rank α n. Otherwise set s=α−m≥1. Let z_i be all m distinct m-th roots and use the m private actual labels
   (E'_B−z_i E'_0) ⊗ b_i,   i=0,...,m−1,
with b_i a D_0 basis. These W labels are genuine pure: the two endpoint words in the rotated order correspond to old indices 0 and 1, differing in one physical digit. Scaling one coordinate is harmless. Their A projection on each long or short group is the binomial x^B−z_i; it is nonzero, with degree-1 deletion irrelevant because B≥2. The private rank is exactly m n. Quotienting these private fibers imposes x^B=z_i in each group, leaving B degrees per long group and B−1 per short group (degree 1 absent).

Let L=Bm. For any cyclic start p∈Z/L choose c=p mod B in [0,B−1] and T=(p−c)/B using representative 0≤p<L. The actual D_0 label ∑_i z_i^T b_i gives a Fourier row at p for W monomial x^c. Indeed degree d reduces modulo x^B−z_i to z_i^{floor(d/B)} x^{d mod B}, and the Fourier vectors (z_i^t)_i form a basis. On short groups all rows at p≡1 mod B are removed. Work with these exact cyclic projected coordinate rows.

For ε=0 the shared genuine W label E'_c+e'_c, 0≤c<B, together with this D_0 label gives the A-vector coefficient f_p∈A projecting as
- f_p at row p,
- D_1 f_p at row p+1,
- κ D_1² f_p at row p+2 if c≤B−2, and no latter term if c=B−1.
All indices are mod L. This is precisely the first/second nilpotent shift on W degree, followed by the binomial Fourier identification. In particular the last degree shift from c=B−1 to B is legitimate and becomes the next period's residue 0, whereas its second shift vanishes. All chosen shared W labels are pure because E'_c and e'_c differ only in the pairing physical factor.

## 4. Easy signs and exact period recurrence

If s≤L−m, choose s distinct starts none with c=1 and use E'_c without the e term instead. All their n columns have distinct surviving rows (including short groups), so are independent. If s≥L, choose every start with these monomial labels, which span every row, and any remaining labels. Both realize the claimed maximum after adding private rank. Equalities are included. The only remaining case is
    L−m < s < L.
Put d=L−s, so 1≤d≤m−1. All starts with residues c≠1 are used. Of the m residue-1 starts, omit exactly d, to be scheduled. Use E'_c+e'_c for every chosen start. All s starts are distinct. Call a period with its residue-1 start included a full period; the others missing periods. In cyclic order j=0,...,m−1 write f_c for its A-vector column coefficient at start jB+c (f_1 forced zero if omitted), and x_j=f_0. Let A=S⊕U, S the k short coordinates (deleted degree-1 row), U the n−k long coordinates, with U ordered first.

The exact remaining kernel equations at ε=0 are as follows. At c=1 only the U rows survive, and there is no second-shift contribution from the previous period's last slot. Thus with y_j=D_1 x_j:
- Full period: (f_1)_U=−(y_j)_U, while (f_1)_S=w_j is an arbitrary input.
- Missing period: f_1=0, with the measured constraint (y_j)_U=0.

All rows at c=2,...,B−1 and the following period's c=0 survive, and their equations are
    f_c = −D_1 f_{c−1} − κ D_1² f_{c−2}
for c=2,...,B, with f_B=x_{j+1}. This includes B=2, when only c=2 occurs. All indices j are cyclic, so x_m=x_0. Each such equation solves its own coefficient with identity. Eliminating these interior variables is therefore a bijection of kernel spaces, not an additional assumption.

By the finite recurrence there are polynomials U_0(κ),V_0(κ) in D_1 and κ with
    x_{j+1}=U_0(κ) f_1+V_0(κ)x_j,
    U_0(0)=(-D_1)^{B−1},
    V_0(κ)=κ(-1)^{B−1}D_1^B+O(κ²).
The first identity is immediate by setting κ=0. For the second, take initial pair f_0=x,f_1=0; then f_2=−κD_1²x, and the leading κ coefficient propagates by −D_1 at each later step. Hence the displayed coefficient is exact and V_0 is divisible by κ. Every polynomial commutes with D_1, so the y recurrence is y_{j+1}=D_1 U_0(κ) f_1+V_0(κ)y_j.

## 5. Nonzero κ via a normalized open queue limit

Choose Γ to be the left cyclic rotation by k coordinates on the ordered n coordinates (U first of length n−k, S last of length k). Choose a diagonalizable B-th root D_1 of Γ: diagonalize the permutation Γ over C, select a nonzero B-th root of each eigenvalue, and use the same eigenbasis. Then D_1 is invertible diagonalizable and D_1^B=Γ. This meets every graph hypothesis above. D_1² shares its eigenbasis, as required.

Let h_j count missing periods strictly before j, so h_0=0, h_m=d. For κ≠0 set
   ytilde_j=κ^{−h_j} y_j,
and for each full period similarly wtilde_j=κ^{−h_j} w_j. For the full transfer h_{j+1}=h_j, giving
   ytilde_{j+1} = D_1 U_0(κ)(−(ytilde_j)_U + wtilde_j) + V_0(κ)ytilde_j,
where the U projection and S input are embedded in A. For a missing transfer h_{j+1}=h_j+1, giving
   ytilde_{j+1} = (V_0(κ)/κ)ytilde_j,
   (ytilde_j)_U=0.
The cyclic boundary becomes ytilde_0=κ^d ytilde_m. All these equations are polynomial at κ=0, using the exact divisibility of V_0. For every κ≠0 the changes are invertible scalar changes of variables and equations.

Now specialize this normalized system at κ=0. Put c_*=(-1)^{B−1} and state z_j=Γ^{-1} ytilde_j. The two steps become
- Full: z_{j+1}=c_*(−(Γ z_j)_U+wtilde_j), with k fresh S input coordinates.
- Missing: (Γ z_j)_U=0, z_{j+1}=c_* Γ z_j, retaining only the S component.
The boundary is simply z_0=0 since d≥1; z_m is not otherwise constrained. Thus this is exactly the zero-start queue from the earlier variable-chain theorem, now with prefix U dimension n−k and tail S dimension k. Both steps use the same left cyclic rotation by k. The extra signs on the retained and free components are nonzero and do not affect the coordinate-path counts.

For completeness, the number of full steps is m−d and missing steps d. They give I=(m−d)k scalar inputs, O=d(n−k) measured outputs. From zero initial state the active independent input coordinates form a terminal interval of size t. Full step retains the rotated U prefix and adds k fresh tail coordinates, t↦min(n,t+k), discarding max(0,t+k−n). Missing step measures the rotated U prefix, retains the wrapped tail, t↦max(0,t−(n−k)), with max(0,n−k−t) unused measures. If I≤O greedily choose full while t≤n−k, otherwise missing; enough missing steps exist by the total count, and once full steps end use remaining missing to drain. Every input is measured, no overflow. If I≥O greedily choose missing while t≥n−k, otherwise full; enough full steps exist by the total count, and after missing end perform remaining full steps. Every measure is fed. The same proof as earlier applies literally: before either exhausted count all nonchosen operations are fully used, so an exhaustion contradicting the inequality is impossible. Each step is a partial coordinate permutation and fresh inputs, so there is no path merging; one fed measurement kills exactly one independent scalar. The normalized zero-start limit kernel dimension is therefore max(0,I−O).

The normalized polynomial system in the variables ytilde_0,...,ytilde_m and the full-period free inputs has this kernel dimension at κ=0. Finite-dimensional rank is at least this value for some κ≠0, by a nonzero minor polynomial. This system is equivalent to the original projected matrix kernel for κ≠0, by the invertible normalization and the exact interior elimination. Conversely the original projected matrix has s n columns and mH surviving rows after the private fibers, so its kernel dimension is at least max(0,s n−mH). These numbers coincide:
   s n−mH=(L−d)n−(L n−m k)=m k−d n=I−O.
Consequently rank is maximal for some nonzero κ at ε=0. Then choose ε≠0 where a maximal projected rank minor stays nonzero, using the explicit polynomial graph-coordinate model in §2. At that value all graphs, radial marks, private labels, and shared labels are genuine physical pure points. This two-stage specialization neither assumes an actual weighted eigenbasis at ε=0 nor asserts that κ=0 was the final cyclic witness.

## 6. Consequence and limits

The private rank m n and additional rank min(s n,mH) give exactly min(α n,m(n+H)). The old radial count is R as in §2, and every added deletion is an independent actual radial mark. Nonzero rank minor and old independence imply a common actual Zariski-open, so the projected result can intersect another genuinely established pure/mixed rank open on the same physical coordinates if one exists.

Together with the independently reviewed H=B g cyclic queue, this covers every integer H in [1,(q_0−1)n], with no divisor restriction. For even-product W, a full doubled selection gives q_0=M/2. For odd W only the actual selected doubled coordinate subproduct is asserted; no hypothetical pairing of the whole odd product is used. The theorem is exact for projected packets, not for arbitrary pure tangent seeds. It is not a complete AOP proportional interval, does not claim priority, and has no Lean verification.
