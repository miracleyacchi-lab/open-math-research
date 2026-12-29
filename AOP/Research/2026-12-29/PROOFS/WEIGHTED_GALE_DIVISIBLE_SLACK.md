
# Exact weighted Gale rank for divisible nonmatched normal slack

AOP three-factor research theorem, 2026-12-29. This extends the previously derived one-off theorem in AOP-One-Off-Matched-Weighted-Gale-Symbolic-20261229.md to arbitrary slack s dividing the actual normal dimension q. Its proof is symbolic under the all-k matched actual normal theorem (independent audit passed). No Lean validation or whole-AOP/novelty claim.

## Statement

Let k≥3, q≥2, 1≤s<q with s|q. Put m=q/s≥2. Choose old dimensions d,b≥k such that d+b−2=(k−1)q, and assume q≤d−1, 2m≤b−1, m≤k+1, r0=db−kq≥km+1. Set a=d+s and r=r0+s(b−1)=ab−kq−s. Then for every c≥1 the affine tangent sum at r general actual simple tensors of format (a,b,c) has expected rank min(abc,r(a+b+c−2)). The same holds with axes a,b transposed.

Indeed L=a+b−2=(k−1)q+s, D=ab−r=kq+s, and the local actual normal dimension D−L is q. This is a rank theorem at the specific r, not a claim that r is critical or that all ranks are thereby solved for every format. Example k=4,q=6,s=3,m=2,d=7,b=13 has old r0=67≥9. Then a=10,r=103,c=81 gives ambient 10,530, tangent expected floor rank 10,506 (slack 24 < a+b+c−2=102), a strict nonsquare rectangular floor with 13 not dividing 103. The matched cases and s=1 theorem are included only in the exact domains above.

## 1. Actual s-row extension

Use common old actual pairs (x_i,y_i) in A0×B. Let V0 be their annihilator, dim V0=kq, and N_i^0 the actual q-dimensional normals. The prior matched result gives any k distinguished N_i^0 independent and spanning V0 simultaneously on a nonempty open. Choose χ∈B*, f0 with χ(f0)=1, and basis w_l (l=1,…,b−1) of ker χ.

Extend A by s axes e_p (p=1,…,s). Keep each old pair, and add each actual pair (e_p−v_{p,l},w_l), with v_{p,l}∈A0 independently chosen. The added rows prescribe F'(e_p,w_l)=F(v_{p,l},w_l), where F is restriction to the old A0×B and H_p=F'(e_p,f0) is free. Thus V' is exactly V0⊕C^s, with no additional condition on F and all added scalar equations independent. For old mark i with χ(y_i)≠0, its normal N_i' is precisely the graph of P_i:N_i^0→C^s, where

   (P_i(F))_p = −Σ_l λ_l(y_i) F(v_{p,l},w_l)/χ(y_i),
   y_i=χ(y_i) f0+Σ_l λ_l(y_i)w_l.

This follows by imposing F'(-,y_i)=0 on the added rows; the other normal constraints are the old ones. No assumption about the normals of the newly added labels at the specialized point is needed. The resulting scalar count and q for a generic point in the full pair space are correct since r≤(a−1)(b−1) as q≥2.

## 2. Local actual batched transfer from one overbin

Take a prescribed old (k+1)-set B0bin and t disjoint old k-sets A_1,…,A_t, with 1≤t≤m−1, all mutually disjoint. There are enough old labels by r0≥km+1. The old sum relation space Z_B=ker(⊕_{i∈B0bin}N_i^0→V0) is q-dimensional and projects isomorphically to each component. For an underbin A_α its new sum is the graph of P_Aα:V0→C^s via the old direct decomposition; its quotient is canonically the s added coordinates modulo this graph.

Choose t+1 distinct overbin labels j_α (α=1,…,t+1). Choose auxiliary u_α∈B such that all 2(t+1) y_{j_α},u_α are independent, no other old y_i belongs to their span, and N_{j_α}^0→A0*, F↦F(-,u_α) is injective. The first conditions are generic because 2(t+1)≤2m≤b−1. The kernel of the last consists of forms on (A0/<x_{j_α}>)×(B/<y_{j_α},u_α>) satisfying r0−1 further general pure pair constraints, of generic dimension max(0,(d−1)(b−2)−(r0−1))=max(0,q−d+1)=0. All these independent genericity claims are rank opens on one irreducible old pair and auxiliary vector space, and can coexist with the matched direct sums.

Pick χ0 vanishing on their span and nonzero at every other old y_i, then choose f0 with χ0(f0)=1 and χ1 with χ1(f0)=0 and χ1(y_{j_α})≠0. Put χτ=χ0+τχ1, and include u_α and y_{j_α}−u_α in a basis w_l(0) of ker χ0. Move w_l(τ)=w_l(0)−χτ(w_l(0))f0. The coefficients λ_l of each y_i in this basis are independent of τ. Only choose nonzero v_{p,l} along the basis directions u_α, for every p. Then the leading τ→0 residue of (P_{j_α}(F_{j_α}))_p on Z_B is an arbitrary linear functional P_{α,p} on Z_B, independently choosable across α,p. This is exactly because Z_B projects isomorphically to N_{j_α}^0 and F↦F(-,u_α) is injective, so evaluation on v_{p,l} is surjective onto Z_B*. Sign and χ1 denominator are a nonzero scalar and harmless. Other old P_i are bounded (except selected j_α); all underbin graph functionals are bounded.

Choose the s(t+1) functionals P_{α,p} independent in Z_B* (possible since t+1≤m=q/s). The new overbin relation equals ker b_τ in Z_B, where b_τ:Z_B→C^s is the sum of all old-label graphs. Its leading vector is given in row p by b_{0,p}=Σ_α P_{α,p}. The transfer from its j_α component into the underbin A_α quotient has leading row P_{α,p} for each p, because the underbin graph has no pole. Therefore b_0 and all first t transfer blocks are jointly of rank s(t+1): in their basis the b_{0,p} introduce exactly the independent reserve P_{t+1,p}. This is a nonzero rational minor of the common actual pair extension at generic nonzero τ. It gives b_τ rank s and overbin span V', relation dim q−s, and a simultaneous transfer onto t underbin quotient spaces of dimension st (isomorphism when t=m−1).

At the witness, each selected old normal has actual dimension q, underbins are independent and overbin spans. Use rational pivot charts from their actual scalar/tangent constraints to regard the transfer as a nonempty polynomial rank open on the entire r-pair space. Permute labels and intersect the finitely many required rank opens; the various local specializations are only witnesses for nonemptiness. One common general pair tuple satisfies every specified local batch. All new labels have generic dimensions on additional nonempty opens. This does not replace actual normals by arbitrary subspaces.

## 3. All-c weighted rank

For c≥r choose independent last factors and use the old exact tangent slice formula. For c<r put h=r−c. The required weighted map on true normals is Φ_G:⊕N_i→V'⊗C^h, with scalar h×r G specifying the last-factor kernel. Its rank controls tangent rank as abc−rq+rank Φ_G. We need rank min(rq,hD).

If r≤kh, group into h nonempty independent bins of size≤k. If r≥(k+1)h, use h spanning bins of size≥k+1. These give the appropriate rank since kq<D<(k+1)q.

Otherwise e=r−kh overbins of size k+1 and u=h−e underbins of size k. At coordinate weights G0, the kernel is the direct sum of e relation spaces of dimension q−s; the cokernel is the direct sum of u underbin quotients of dimension s. The surplus rq−hD=e(q−s)−us. Since q−s=(m−1)s, if e(m−1)≥u partition the u underbins into at most m−1 per overbin; if e(m−1)≤u assign m−1 disjoint underbins to each overbin. For each assigned underbin use a derivative weight on its corresponding chosen overbin label j_α, with coefficient 1, all other derivative entries zero. On the G0 kernel projected to the cokernel this derivative is the direct sum of the simultaneous batch transfers. By proof above it is onto in the first case and injective in the second. All local nonzero minors coexist at the same actual pair tuple. Schur elimination of a maximal pivot block of Φ_G0 shows that a nonzero maximal minor of the projected derivative supplies a nonzero leading coefficient of the lifted Schur block at G0+εΔG. Hence Φ_G attains maximal rank.

As always, impose genuine nonzero last-factor directions by intersecting the rank-minor open in G with the nonempty full-row-rank open and every coordinate vector outside its row span (h<r). This resolves even ordinary bins with a single label at a special G0; no tangent is invoked at a zero tensor. Substitute the achieved rank into the exact conormal dimension formula and use Terracini. QED.

## Scope

The divisibility s|q is an actual grouping condition; arbitrary remainders require sharing underbins among multiple overbins, which is not authorized by this proof. The dimensional and old-label hypotheses above are necessary for this local pole witness; do not remove them by counting. This extends the one-off proof without additional finite checks or any H3 use.
