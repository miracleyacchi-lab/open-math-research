# Exchange-symmetric reduction for all square formats

2026-12-08. Assigned parent Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2 remains OPEN. Start main 92cfeb06a45f9012445cc0b36f3b261a6b75b287. Full local proof SHA256 cd6cd921213a4aab1604f22c8ef43583cfd54935b8b69e03cae75c5b91893355. Prior full-relation jets/support-cut noncancellation reviewed. No literature priority claim.

## Exact exchange pencil

Let dim A=a, dim W=m. Actual factors x_i,w_i±t u_i and fixed complements to w_i supply all three tangent arms (complements valid on an open set). In A tensor Sym²W plus A tensor wedge²W, replace two long arms by sum/difference. With sym(v,w)=(v tensor w+w tensor v)/2, alt(v,w)=(v tensor w-w tensor v)/2, the exact matrix is J(t)=[[S0+t² S2,t B],[t C,K0]]. Radial columns e: S0=e tensor w_i², S2=-e tensor u_i², C=2e tensor alt(u_i,w_i). Plus long arm v: S0=2x_i tensor sym(v,w_i), S2=0, C=2x_i tensor alt(u_i,v). Minus arm v: B=-2x_i tensor sym(v,u_i), K0=2x_i tensor alt(v,w_i). Plus columns n+=r(a+m-1), minus n-=r(m-1); target N±=a*m*(m±1)/2.

For any fixed data split the minus domain into a pivot complement of ker K0 and ker K0, k=rank K0. Choose Q extended left inverse on pivot part, π_A quotient im K0. Subtract t Q C from pivot variables: remaining plus columns (S0+t²(S2-B Q C),t π_A C); remaining minus columns (t B|ker K0,0). Put b0=rank B|ker K0, π_S quotient its image. Divide pure symmetric kernel columns and remaining skew rows by t. EXACT for t≠0:
rank J(t)=k+b0+rank M(t²),
M(s)=[π_S S0+s π_S(S2-B Q C);π_A C].
At perfect budget, if b0=n--k then det J(t)=c t^(N--k+b0)det M(t²), c≠0; otherwise det identically zero. All actual data x,y,z are parameterized at each t≠0 by invertible substitution w=(y+z)/2,u=(y-z)/(2t). Thus generic rational-pencil full row rank is equivalent to the original tangent problem, not merely a sufficient specialization. Prior fixed-pencil termination applies to M(s).

## Alternating block injection for all critical squares

For every a≥2,m≥2,r≤floor(am/2), K0 generically injective. Attain maximum then delete labels. Split A into 2-groups and at most one 3-group. For d=2 place m marks w_i=e_i and pairwise nonproportional x_i∈C²; each wedge coordinate receives two independent columns. For d=3 partition W into 2-planes and one line if m odd. In each plane three w=(e1,e2,e1+e2), x_i independent. Within plane wedge target full. For two planes, cross block consists of 12 columns x_i tensor w_i tensor f_j and x'_i tensor e_j tensor w'_i. Set x_i=e_i and x'_i rows [[6,2,9],[9,0,1],[1,1,5]], same w triple. Lexicographic coordinate determinant 378, det x'=-13, exact scaled inverse in Lean candidate and reproduce_budget.py. For all pairs simultaneous nonzero minor product in common actual x parameters. Extra odd line one mark x with all coordinates nonzero in every triple basis. Cross span of three x_i tensor w_i intersects x tensor plane trivially since intersection vector must be proportional to every w_i; rank5. Hence floor(3m/2) marks. Direct sum gives floor(am/2). For critical square r=ceil(am²/(a+2m-2)), a≥3,m≥a, indeed r≤floor(am/2), including odd am since am(a-2)≥a+2m-2. No exceptional-case assumption needed for this block.

## Symmetric block surjection for ALL a≥9,m≥a

Put q=floor(r/a), u=m-2q≥0. Two sufficient criteria:
(I) r-q≥(m-q)(m-q+1)/2.
(II) r-dmax*q≥u(m+1)/2, dmax=2 even a,3 odd a.
(I): first factor a lines, q active labels each, surplus labels arbitrary. Each slice choose q active w independent coordinates; conormal symmetric form vanishes on their span. Remaining radial evaluations coordinate and pair sums in (m-q)-quotient kill all entries.
(II): first factor 2/3 groups as above, d*q active labels per group, remaining r-d*q supplying radial evaluations including surplus own labels. For d=2 choose 2q coordinate marks with pairwise distinct x lines. For d=3 use q active 2-planes with triple construction from alternating block. All active-active symmetric blocks killed: diagonals by radial evaluations, offdiagonal by independent x or actual 12-column cross certificate. Inactive u-space symmetric block killed by u(u+1)/2 coordinate/pair-sum radial evaluations. For each inactive coordinate f and each active pair use one radial evaluation f+v. d=2 v=e_i+e_j; the two cross entries in distinct annihilator lines of x_i,x_j must both vanish. d=3 v=e1+2e2; in x-triple basis each of three cross forms on active plane vanishes on its w_i, evaluation at noncollinear v kills each. Thus q*u extra evaluations, total u(m+1)/2. All local minors are nonzero polynomials in same parameter space of specified first groups and unrestricted common w labels, so simultaneous genericity; no independent fictitious radial points.

For a≥38,a≤m≤2a let D=a+2m,t0=m²/D. q≥t0-1,r-q≥(a-1)t0. Sufficient for (I): 2(a-1)t0≥(m-t0+1)(m-t0+2). Multiply difference by D²/m²: a²+2am-m²-2D-3(a+m)D/m-2(D/m)²≥a²-37a-18≥0 using D≤5a,D/m≤3,m≤2a. For a≥38,m≥2a, u≤(a+2)/2, r≥a q, so (II) follows from (a-3-u)m≥(a-2)u. Lower a(a-8), upper (a²-4)/2; inequality a²-16a+4≥0. For 9≤a≤37, U=floor((a+2)/2), a-3-U>0; same inequality for m≥ceil((a-2)U/(a-3-U)). Remaining exactly375 integer pairs checked in reproduce_budget.py, all pass (I) or (II). This is a proved finite remainder, not extrapolation. Hence generic S0 surjective for all a≥9,m≥a. Combine with independently proved K0 injection by common nonzero minor product.

## Actual reduced global obligation

For all a≥9,m≥a set σ=r(a+2m-2)-am², δ=(m-1)(am/2-r)=N--n-. Then dim ker S0=δ+σ, dim coker K0=δ, δ≤a(a-2)(m-1)/4 and δ<am²/6. First-jet test H(U)=π_A C(U)|ker S0 is actual δ×(δ+σ). Surjective H implies full rank M(0), hence original full rank; at perfect budget valuation exactly δ. More generally choose S0 pivot columns P and kernel basis N, A(s)=(S0+sT)P, T=S2-BQC, A(0) invertible. Exact remaining rational matrix H(s)=π_A C N-s π_A C P A(s)^(-1) T N, dimension δ×(δ+σ). Full row rank equivalent to original on fixed arc. Generic base maximality now proved, global noncancellation still open. No universal assertion of H(0).

First-order gauge: U_i=T w_i+λ_i w_i contributes zero to H. Common derivative D_T of (I+tT) tensor (I-tT) on S0 differs from C only by alternating long-arm columns K0, and line slopes give only K0 contributions. Thus π_A C(U)|ker S0 unchanged. For generic projective frame w_1..w_{m+1}, write w_{m+1}=Σ c_i w_i all c_i≠0. Choose T w_i=u_i+λ_i w_i with λ_i coordinate of u_{m+1}-Σ c_i u_i divided by c_i. Subtract T and line slopes: all first m+1 u_i zero, same H. Effective slope dimension (m-1)(r-m-1) when r≥m+1. This is first-order, not full-pencil gauge equality. A common GL arc has unchanged full tangent rank for generic t.

## Evidence and scope

See AUDIT.md. Exact finite field checks incl r86 at 15×16×16 with independently checked null products L K0=0,S0 N=0 and rank510 of L C N of size510×540 at both primes. This proves the particular format over C by pivot lifting, no new literature claim. No arbitrary-width full rank conclusion. Large direct dense run timed out, replacement compressed first-jet checks complete. Local Lean unavailable. Lean candidate verifies only cross certificate, Schur identities and quota identity; full geometry unformalized.

References: arXiv:0805.3777, math/0607191, 0809.4837 (Abo–Brambilla background on Segre–Veronese, not used as black box), 2503.21972 (asymptotic result not original proof), exact FormalConjectures target. Next prove actual common-factor H(U) surjectivity or exact H(s) rank uniformly. No official submission.
