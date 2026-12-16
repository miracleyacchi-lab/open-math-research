# Audit 11: a stronger uniform dual submersion gate

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Official domain: 4 <= a <= b < c < (a-1)(b-1). The target is the actual tangent-span witness on Fin (2abc+1), not just a numerical generic-rank estimate.

Frozen dependencies: integrated proof 406860f29b06ae98dba887dbedf753496ea0803d; DUAL_SUBMERSION.md at e4a9da0519249347ba7059daf27d2121e06b2634, path 2026-12-15/non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md; BALANCED_HESSIAN.md at 141001c10a68f0a6627a01fb447b7a6a893048dd.

## Theorem (uniform auxiliary submersion, independent characteristic-zero proof)

Let 3 <= a <= b, N=ab, L=a+b-2, and 1 <= e <= R < N. Define K=min{k in [1,a]: k(a+b-k)>R}. Let R_j=x_j tensor y_j be general nonzero decomposable pair vectors. For every full-spark list u_1,...,u_R in C^e (every e members independent), the differential of the map sum_j u_j tensor R_j is surjective if

    R(2K-e+1) > e(N-e).                         (NEW)

The order of quantifiers matters: there exists a nonempty Zariski open of pair configurations on which this holds for ALL full-spark lists, including lists that depend on the pairs.

Proof. The projective rank <= k locus of a-by-b bilinear forms has dimension k(a+b-k)-1, by rank factorization. Every nonzero form imposes one equation on the projective Segre of pairs. The incidence of such forms vanishing on R pairs has dimension at most k(a+b-k)-1+R(L-1). For k<K this is less than RL; hence outside its projection closure, every nonzero form vanishing on the general R pairs has rank at least K.

If the differential fails, a nonzero annihilator is a linear map F:C^e -> (C^a tensor C^b)^*. Varying u_j gives F(v)(R_j)=0 for every v and j. Varying both pair factors gives F(u_j)(x_j,-)=F(u_j)(-,y_j)=0. Set f=rank F, U=image F. Then 1<=f<=e. All nonzero forms in U have rank >=K. The full-spark condition implies at most e-f of the u_j lie in ker F: any subset of <=e members is independent, since it extends to e members. Thus at least s=R-e+f distinct indices have a nonzero form G in U singular at their pair.

Parameterize U directly in Gr(f,N), of dimension f(N-f), instead of parameterizing F and all the u_j. For fixed U whose nonzero forms have rank >=K, the pairs singular for at least one nonzero G in U form a set of dimension <= (f-1)+L-2K, since for each [G] in P(U) the two projective kernels have dimensions a-rank(G)-1 and b-rank(G)-1, or are empty. The condition on U is open (the projective determinantal rank <K incidence is proper). If a kernel is empty it contributes no pairs. For any choice of s indices, the incidence dimension is at most
    RL + f(N-f) - (R-e+f)(2K-f+1).
This upper bound discards the common vanishing constraints on other pairs; discarding them can only enlarge the bad set. There are finitely many f and index subsets. Write
    M(f)=(R-e+f)(2K-f+1)-f(N-f)
        =(R-e)(2K+1)+f(2K+1-(R-e)-N).
As 3<=a<=b and K<=a, 2K+1<=N, so M is nonincreasing in f. Its minimum on [1,e] equals M(e)=R(2K-e+1)-e(N-e)>0. Therefore each bad incidence has dimension <RL, and the finite union of its projection closures is proper in the irreducible pair configuration space. Avoiding it and the preceding low-rank incidence proves the assertion. No claim of a converse. QED.

## Consequences and comparison

The previous sufficient gate (3) in DUAL_SUBMERSION was
    2K(R-e+1)>eN+(e-1)R.
The new margin exceeds the old margin by exactly 2K(e-1)+e^2. Thus every old successful gate remains valid, and the new gate is strictly stronger as a numerical test. It can replace the auxiliary-submersion gate wherever the same full-spark and generic-old-pair hypotheses are already justified. It does not itself prove those hypotheses for a new geometric incidence.

In the original selected-tangent argument set R=r-t and e=t-q. Under that argument's permutation-invariant irreducible-family and independence hypotheses, the same incidence dimension count gives t(L-1)>=e(E-q) using NEW instead of (3). This is a conditional strengthening of that downstream result, not a new proof of every selected-contact or mixed-root lemma.

An exact relevant example: (a,b,c)=(25,25,91), L=48, r=410, E=215, t=10, q=1, e=9, R=400, K=11. Old margin=-201; new margin=56. The selected-tangent inequality would require 470>=1926, impossible if the downstream hypotheses hold. This example only illustrates the stronger gate; no claim that a defect with q=1 exists or that this triple was previously uncovered.

## Correction/clarification of the previous audit's graph block

The frozen BALANCED_HESSIAN §3 uses a private row T f1, with image in V contained in image(f2). The composition f2^{-1} T f1 is only interpreted on that image, using f2:Y0 -> W0 direct-sum V as an isomorphism. The arm of the test mark (e1+ej) tensor y0 is the image of f1+T f1, not T f1 alone. Thus the graph is not the image of the private row alone. The archived construction has this distinction; the shorthand in the preceding run's report needed clarification.

## Scope and remaining obligations

This audit proves NEW for arbitrary dimensions and full-spark auxiliary coefficients in the stated range. The algebraic proof does not rely on finite tests. The frozen integrated proof claims full coverage but not Lean acceptance. In particular DEEP_CLUSTER, NEGATIVE_BEYOND and all generic-symmetry/actual-contact dependencies remain to be independently audited. No matrix catalog replay was performed in this run; do not add counts to the earlier 1547/4304. No H2, Lean, or official submission changes.
