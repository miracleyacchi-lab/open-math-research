# c5 room one: improve exceptional quadratic fiber loss from three to two via bounded-rank pencils

Status: proposed proof, independent audit requested. This extends the c5 small-room two-radial and final critical-divisor proof to R=1 under its stronger h≤L/100 size gates, conditional on their audits. It does not treat R=0.

## 1. Goal and retained assumptions

Keep all of FiveAxis-SmallRoom-QuadraticFibers-TwoRadials and FiveAxis-SmallRoom-CriticalDivisor-FinalRotation, but allow 1≤R≤6. In particular c=5,b=2,L≥100000,h≤L/100. The exact leading proof works already for R≥0, and the MixedPolar-UniformLowRankSpans-LinearRelations proof covers R=0,...,6. All scalar rank-spectrum bounds in the two-radial proof hold without change for R≥1 (their bounds on r,m,F were uniform even for 0≤R≤6). We refine only the low-threshold exceptional spectra s0=m+16, m=r−k−2−α, α=0,1. In the opposite and zero eigenvalue types we already know rank≤s0 coefficient λ's span dimension≤3 (projective span≤2). We prove that their actual projective locus has dimension≤1, rather than merely its span bound. A generic codim-two linear subspace avoids it (projective dimension sum<ambient dim), so the row-subsystem fiber proof of the two-radial note loses at most two rows, instead of three.

If a projective rank≤s0 locus in span dimension≤3 had dimension two, it would equal the entire projectivization of a 3D coefficient subspace (closed subset of P² of dimension two is P²). Thus it suffices to exclude uniformly any 3-dimensional λ-plane all of whose transformed scalar Hessians have rank≤s0. We count the stronger pencil constraints, not just independent low-rank rows.

The numerical bounds here include r/L∈[.4,.401], L−r≥.599L, s0≤.201L, forbidden mixed symmetric dimension F≤.005005L², projection parameter dim 2r(L−r)≤.4812L². Three independent λ vectors cost ≤3r≤1.203L. All decimal constants are terminating rationals.

## 2. Symmetric bounded-rank pencil dimension gain

Let n×n symmetric matrices A,B satisfy rank A=s and rank(A+tB)≤s for all t. By congruence put A=diag(Id_s,0). In the matching blocks write B11,B12,B22. The Schur complement of Id_s+tB11, invertible as formal power series, must vanish:
tB22−t² B12^T(Id+tB11)^−1 B12=0.
Thus B22=0 and B12^T B12=0. Columns of B12 span a totally isotropic subspace of C^s of dimension p≤floor(s/2). The isotropic p-Grassmann has dimension p(s−p)−p(p+1)/2: choose ordered independent isotropic orthogonal vectors successively (the kth lies in orthogonal complement of previous and a nonzero quadratic equation, since the quotient nondegenerate dimension≥2), dimensions s−k, then mod GL_p. This also gives the required upper bound alone. Choosing B12 in that p-plane adds p(n−s), so total B12 dimension ≤pn−(3/2)p²−p/2. If n≥(3/2)s, this is ≤(s/2)n−(3/8)s², by monotonicity for p≤s/2. Compared with unconstrained s(n−s) cross entries this loses ≥s(n/2−5s/8) dimensions. Thus for fixed rank-s A, the set of B in the bounded-rank pencil has codimension at least
(n−s)(n−s+1)/2 + s(n/2−5s/8)
in all symmetric B. The first term is B22=0; the extra term is the true isotropic cross loss. The rank-s A locus itself has the first codim. This includes s=0.

## 3. Exclude a 3-plane in the opposite-eigenvalue low-rank locus

Fix P decomposition dimensions u=r,z=L−r. In the opposite type, transformed matrices are block diagonal (both nonzero scaled diagonal blocks); cross block of the original matrix irrelevant. If every combination of a 3D coefficient plane has total rank≤s0, choose λ_1 generic in it achieving the maximum rank s_u of the u-block and s_z of the z-block simultaneously (two nonempty opens of an irreducible plane). Their sum s=s_u+s_z≤s0. Choose λ_2,λ_3 completing a basis. Each pencil with λ_1 has individual block rank bounded by those maxima. Apply §2 to both B rows in each diagonal block. The first row costs base rank codim, the other two base+extra each. Thus in the full symmetric row tuples codim≥
(3/2)[(u−s_u)^2+(z−s_z)^2] + 2Σ_{n=u,z} s_n(n/2−5s_n/8).
Here n≥.4L and s_n≤.201L guarantee n≥1.5s_n and n/2−5s_n/8≥.074375L. Also the base term≥3(L−s)^2/4 by Cauchy. Therefore if s≥.15L, after restricting three rows to the mixed subspace (subtract 3F), codim/L²≥
3(.799)^2/4 + 2*.15*.074375 −3*.005005 = .48609825.
If s<.15L, use the base alone ≥3(.85)^2/4−3*.005005=.52686. Either exceeds projection + λ parameter dimension L² coefficient .4812 plus 1.203/L. At fixed independent λ evaluations the three Hessian rows are arbitrary independent mixed parameters (same argument as prior rank spectrum). Vary P and λ_1,λ_2,λ_3 and finite max rank choices; the incidence has proper projection to Q. Thus generic Q uniformly has no such opposite 3-plane. The condition of the bounded pencil is polynomial (vanishing coefficients of all relevant minors) and the dimension stratification is constructible.

## 4. Exclude a 3-plane in the zero-eigenvalue low-rank locus

In zero type, every mixed transformed matrix of rank≤s0 has rectangular cross block rank≤floor(s0/2). In a putative 3-plane choose λ1 with cross rank p maximal, ≤.1005L. For each other row, the rectangular pencil rank(A+tB)≤p. Put A in rectangular rank-p normal form with identity p×p. The Schur complement gives B22=0 and B21 B12=0. If a=rank B12, then B12 has dimension a(z−a) in p×(z−p), and B21 of size (u−p)×p must kill its image, dimension (u−p)(p−a). The combined loss from the unrestricted cross blocks B12,B21 is
(p−a)(z−p−a)+a(u−p) ≥ p min(z−2p,u−p) ≥ .2995 p L.
Consequently the three full symmetric matrix rows, counting only constraints on their cross blocks, cost at least 3(u−p)(z−p)+2*.2995pL (the first row rank locus and both extra pencil conditions). Subtracting 3F for mixed rows, and setting x=p/L≤.1005, this gives codim/L²≥
3(.2396−x+x²)+.599x−.015015,
since u z/L²≥.4*.599=.2396. This expression decreases on the entire x interval, and at x=.1005 equals .49278525. Again it strictly exceeds projection plus λ parameter cost .4812+1.203/L. Varying independent λ rows and P thus excludes any zero-type 3-plane for generic Q uniformly. The argument applies irrespective of which eigenspace has eigenvalue zero; the cross matrix can always be represented with the u=r side first.

## 5. Exact propagation to R=1

The previous low-spectrum proof gives projective span dimension≤2 in exceptional types; §§3–4 exclude a 2-dimensional locus, so actual projective locus dim≤1. In the arbitrary constant output quotient of dimension m, take a row subspace of codim at most 2 disjoint from it (generic projective center), possible by dimension; regular type still loses at most 1. The same intermediate rank≤2m spectrum bound (span≤9), high-rank and affine-gradient incidence proof now gives all affine fibers of the exceptional quadratic maps dimension≤L−m+2 instead of L−m+3. No parameter cost for selecting the complementary row subspace is needed: the fiber dimension inequality is existential for each fixed arbitrary quotient and map.

Thus at fixed good v, for a genuine relation with quadratic coefficients not all zero, the moving-w bad codim is ≥R+3−α in BOTH regular and exceptional types (regular loses 1 with one ratio parameter, exceptional loses 2 with none). For R≥1,α≤1 this is≥3. The independently proved linear-only case supplies at least the same required codim. Hence the reflexive quotient and both actual radial repairs of FiveAxis-SmallRoom-QuadraticFibers-TwoRadials carry over verbatim to R=1. All critical-divisor, low-degree product and root-selection inequalities of FiveAxis-SmallRoom-CriticalDivisor-FinalRotation also remain valid for R=1 (same r bounds, Ψ degree k+7≤r−4). This gives the final genuine skew and lower rank at c5 R=1 after auditing the dependencies.

At R=0, α=1 the new bound is only 2, not 3, and cannot justify the reflexive no-divisor radial proof as written. No claim of mixed-perfect closure is made.