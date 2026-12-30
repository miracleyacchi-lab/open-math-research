# Typed-base quantitative near-integer band: uniform even when donor ratio diverges

30 December 2026 JST. Immutable arithmetic strengthening of accepted/candidate typed-base source `AOP-2-PairedPolynomial-TypedBaseRationalPoleBasis-UnboundedDonorRatio.md`. No new geometric lemma. It removes its compact UPPER slope restriction for actual critical ranks with h≥C√b. The near-integer small h=O(√b) strip remains outside this argument.

Fix a≥2n≥6,n≥3 and positive ε. Put ξ=(3−sqrt5)/2=1/β_3. There exist constants C,B depending only a,n,ε such that for every integer b≥B,c>0 and actual critical r=floor or ceil(abc/(a+b+c−2)) with
    r=bn+h, 0<h<b,
    h≥C √b, z/h=(b−h)/h ≥ 2+ξ+ε,
the exact finite typed-base theorem applies (p=3, some integer k≥2). Thus expected tangent rank at that literal critical integer, independent of denominator and without a uniform upper bound on z/h. If both critical integers meet these gates, all ranks by monotonicity.

Proof. Write σ=r/b, Δ=abc−r(a+b+c−2), so |Δ|<a+b+c−2. Since n≤σ<n+1 and A=a−n≥n≥3, identity
    (a−σ)(c/b) = σ(1+(a−2)/b)+Δ/b²
shows c/b between fixed positive constants c0,c1 independent b,h for large b: use |Δ|/b²≤(1+c/b+(a−2)/b)/b, rearrange upper/lower by coefficient a−σ∓1/b, and use a−σ≥A−1≥2 and σ≥n. For example choose sufficiently large B so lower RHS σ(1+(a−2)/b)−1/b−(a−2)/b²≥n/2, upper RHS≤2(n+1)+1 and a−σ−1/b≥(A−1)/2; then c0=n/[2(a+1)], c1=[4(n+1)+2]/(A−1) suffice. Thus |Δ|≤C2 b, with C2 fixed. Exact identities from prior signed arithmetic:
    E=K−n(a−2) = (h/b)(c+a−2)+Δ/b,
    Q=w+(n+1)(a−2) = ((b−h)/b)(c+a−2)−Δ/b,
    z E−h Q=Δ.
Hence E≥c0 h−C2≥(c0/2)h for sufficiently large b under h≥C√b, and E→∞ uniformly. In particular E≥v=(n+1)(d+1). Put λ=z/h; then
    |Q/E−λ|=|Δ|/(h E) ≤ 2 C2 b/(c0 h²) ≤ 2 C2/(c0 C²).
Choose C large enough so this is less than min(ε/2,(1−ξ)/2,(β_3−2)/2). (If λ≥3, last two margins suffice independently of ε.)

Choose k=2 when λ<3, and k=floor λ−1≥2 when λ≥3. In first case residual left θ=λ−k lies in [ξ+ε,1); in second θ∈[1,2). Both have a fixed strict margin inside (ξ,β_3). Residual right (Q−kE)/E differs from θ by the bounded error above, hence in same strict open cone. Thus z0=z−k h,q0=Q−k E positive, exact width-three pair cone inequalities hold. Need show the actual many-pole stack condition for L=k+3, not assume fixed k.

We have K/c=1/(1+λ)+e with |e|≤C3/b for constant C3, by bK−h c=r(a−2)+Δ and c≥c0 b. Since λ≥2+ξ+ε, K/c<1/2 eventually, f=c−2K≥0. Stack (k+2)K≤A f is equivalent (k+2+2A)K/c≤A. Its main ratio (k+2+2A)/(λ+1) has uniform positive margin below A: if λ≥3, k+2≤λ+1 so ≤1+2A/(λ+1)≤1+A/2<A (A≥3). If λ<3 then k=2 and ≤(4+2A)/(3+ξ+ε)<A because A(1+ξ)>4 for A≥3 (3(1+ξ)≈4.146). Error contribution ≤C3(k+2+2A)/b ≤C3(λ+2+2A)/b = O(1/h)+O(1/b) uniformly, tending to zero since h≥C√b. Thus exact stack holds at sufficiently large b. All other finite gates satisfied, with k arbitrarily large if h/b small; typed rational signature proof consumes k+3 actual poles with no upper degree bound on k (each base uses private P type, residual p=3≤n). Apply it to the literal actual critical r.

No claim λ near2 or h below C√b, no claim generic all widths or all ranks if only one critical rank meets gates. AOP exception handling is irrelevant a≥6 here. This is a uniform broad band with h→∞ even proportion α=h/b→0, not merely fixed rational affine rays.