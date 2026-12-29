# Quantitative codimension of failure of actual projected first-jet intersection under the final velocity

Status: general elementary auxiliary lemma, with actual tangent use specified, independent audit requested. It strengthens the earlier generic Dilworth projection result by a lower bound on the codimension of the failure locus when all but one velocity are fixed generically. It does not prove that the subsequent mixed quadratic restriction or actual higher-order repairs have the corresponding ranks.

## 1. Abstract lemma

Let H_1,...,H_m be subspaces of V^*, dim V=n, each of dimension d with 1≤d≤n and m≥2. Suppose their actual sum rank function is
dim Σ_{a∈I} H_a = min(n, |I| d)
for every subset I, in particular md≥n. For x∈V, put H'_a(x)=H_a∩x^⊥. On the open where each H_a has nonzero evaluation on x, consider the bad locus
dim Σ_a H'_a(x) < n−1.
Then its affine codimension is at least
C=d+min(n,(m−1)d)−n−m+2.
Including the locus where one of the evaluations vanishes, the codimension bound is min(d,C) (a nonpositive bound is vacuous).

Proof. Failure is equivalent to existence of y∈V not in Cx annihilating every H'_a. Since H_a(x)≠0, there is a scalar λ_a with f(y)=λ_a f(x) for all f∈H_a. Not all λ_a can agree, because Σ H_a=V^*. Replace y by (y−λ_i x)/(λ_j−λ_i) and the coefficients by the same affine transformation, choosing a pair i,j with λ_i≠λ_j, to normalize two coefficients to 0,1. Hence at most m−2 scalar parameters remain, with finitely many chosen pairs; this transformation preserves y∉Cx.

For a fixed normalized λ choice take a nonempty proper class I of equal coefficients with value λ_0; J is its complement. Change variables to δ=y−λ_0 x,x. The linear constraints for a∈I act on δ alone and have rank rank(H_I)=min(n,|I|d). On the subspace δ=0 the remaining J constraints act by nonzero scalar factors on H_a(x), and hence have rank rank(H_J)=min(n,|J|d). The full linear map on δ,x has rank at least their sum: first project to I outputs, then restrict to their kernel, which contains all δ=0. As |I| varies between 1 and m−1, this sum has minimum at an endpoint (the function min(n,sd)+min(n,(m−s)d) is concave in s), namely d+min(n,(m−1)d). Thus the fixed λ solution dimension in (x,y) is≤2n−d−min(n,(m−1)d). Vary normalized coefficients of dimension at most m−2; the linear rank-stratified incidence is constructible and projection to x cannot increase its dimension. This is the claimed codimension. Each H_a's evaluation-zero locus has codim d, proving the inclusive statement. No coefficient independence or tensor mixing is inferred from the rank function.

## 2. Actual star application with arbitrarily many extra velocities

Use actual first-jet subspaces G_a from the already audited ActualProjectedFirstJet-DilworthTruncation and arbitrary-axis one-extra theorem. Let m selected linear slices, each genuine r-plane in V_chart^*, sum rank min(L,|I|r). Fix a genuine generic U0 of dimension p=j−1, avoiding all successive rank-drop opens. The actual generic hyperplane/Dilworth truncation gives H_a=G_a∩U0^⊥ of dimension d=r−p in (V_chart/U0)^*, n=L−p, with exact rank function min(n,|I|d). Assuming 1≤d≤n, md≥n, the above lemma bounds the locus of additional velocity x modulo U0 where either some B_a restricted to U=U0+Cx loses rank j or where the common direction space exceeds U. Indeed the latter is exactly the annihilator of Σ_a(G_a∩U^⊥), and the former is H_a(x)=0. In full V_chart the same codimension holds by the linear quotient. Thus for every such fixed generic U0 the joint linear-preserving direction basis has its expected common-intersection dimensions off a locus of codimension ≥min(d,C).

For the actual two-extra odd-axis star c=2b+1, choose all m=2b linear slices, p=1,d=r−1,n=L−1. The bound becomes
min(r−1, r−1+min(L−1,(2b−1)(r−1))−(L−1)−2b+2).
Under the broad many-factor size gates and R=cq−2L≥0, this is ≥3. For b≥2, (2b−1)(r−1)≥L−1 because (2b−1)q≥L for b≥2 (indeed (2b−1)*2/(2b+1)≥6/5), so the bound is r−2b+1, ≥3 by q≥2L/(2b+1) and L≥4c²+4c. For b=1, it is min(r−1,2r−L−1), ≥3 from 3q≥2L and L≥4c²+4c. Hence the actual S1(U)+S2(U) basis of the previous OneVelocityProjection note loses independence only on codimension≥3 as the last velocity varies with the first fixed generically. This is stronger than its generic-open result and is useful to separate linear-arrangement degeneracies from the mixed quadratic projection's possible extra degeneracies.

Important limitation: This does not imply that H_Q(v) on that basis has rank-drop codim≥3 (or even ≥2). That is still a separate nonlinear issue, and no reflexive cubic-repair argument may assume it without proof.