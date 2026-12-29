# General first factor: symbolic multi-chain Jacobian bound

A generalization of AOP-2-Three-Factor-Symbolic-Bidiagonal-Blocks.md. Mathematical proof by rank-open intersections, no Lean or literature-priority claim. Does not prove general AOP.

## Statement

Let vector dimensions be a,b,c with a≥3, p=a−2, D≥1, b≥pD. Write b as the sum of positive integers m_{j,l}, 1≤j≤D, 1≤l≤p. Put m_j=Σ_l m_{j,l}, k_j=(a−1)m_j−p, r=Σ_j k_j=(a−1)b−pD, and L=a+b−2. For c≤r the generic affine rank at r is at least

    abc − Σ_{j,l} max(0, c−k_j−m_{j,l}(r−c)).

The sum before positive parts is exactly abc−r(c+L). Thus common weak sign gives the exact expected affine rank. For c≥r the expected rank is always attained at this r. In particular if pD divides b, the rank at r has expected dimension for every c, since equal m_{j,l} give equal summands. This treats codimension d=ab−L−r=p(D−1), not every d when p>1.

## Local chain construction

Let A have dimension a and C_jl be a B-chain of dimension m≥1. On A choose general linear forms L_i,K_i, i=0,...,m−1. Define the (m+1)-dimensional dual conormal column space V of the m×(m+1) bidiagonal pencil M(x) with row i entries L_i(x),K_i(x) in consecutive columns. Injectivity from column coefficients is proved by pairwise independence of L_i,K_i. Its annihilator is spanned by the following pure marks:
* For each diagonal intersection ker L_i∩ker K_i, take p independent A-vectors, paired with B basis vector e_i.
* For each adjacent intersection ker L_i∩ker K_{i+1}, take one general A-vector x; pair it with a B-vector supported exactly on i,i+1 that cancels the shared column at x.
They all annihilate V. They are independent by sequential B-coordinate elimination: at coordinate i start after eliminating all earlier adjacent terms, and the next adjacent A-vector is outside span of the p diagonal A-vectors because K_i(x) is nonzero. There are pm+(m−1)=(a−1)m−1 vectors, matching the annihilator dimension. At a foreign x, the conormal of x⊗C_jl in the quotient is a single line given by signed L-prefix/K-suffix products. It spans the whole (m+1)-dimensional conormal coordinate space as x varies, because these polynomials are independent for generic forms (specialize all L_i=X, K_i=Y for independent monomials as a polynomial nonvanishing witness).

The entire A-tuple of these marks is dominant over the corresponding product of projective A-spaces: first freely prescribe the p diagonal A-points for each i; their span is codimension two. Freely prescribe the adjacent points, and take L_i as the unique line of linear forms annihilating the i-th diagonal span and the forward adjacent point, K_i the corresponding backward choice. At both ends one form has independent choice from the two-dimensional annihilator. All desired nonvanishing and independence conditions hold for generic choices; e.g. they can also be seen on the irreducible incidence parametrization by first taking generic forms then choosing generic vectors in every intersection. Thus foreign normal lines in each chain simultaneously have full spark, even when many foreign A-points come from the same chain or the same outer B-block.

## Outer blocks and why this open argument is legitimate

Take B=⊕_j B_j, each B_j the direct sum of its p chains. For each j choose k_j marks whose B factors are in B_j. At the special chain tuple just constructed the point span S_j is annihilated by the direct sum of p independent V's, and Q_j=(A⊗B_j)/S_j has dimension m_j+p. The full true tangent will be taken at a generic tuple *within each B_j*, not necessarily the pencil specialization. In the space of parameters of these marks, the following are nonempty rank-open conditions:
(1) The pure marks in each j are independent (provided by the chain tuple).
(2) The local tangent at every own point fills Q_j modulo S_j. Fix one own point; its local affine tangent has dimension a+m_j−1. The quotient of A⊗B_j by this tangent has dimension k_j−1. Pure tensors span the quotient, so choose its basis from the k_j−1 other points, furnishing a nonzero determinant for this condition independently for each own point. Intersect the rank opens. This condition need not hold at the same explicit chain witness.
(3) For each j, the specialized rank bound below for the artificial quotient tangent using all of Q_j in each own direction, and foreign projected A-point⊗B_j variations in other directions. At the chain witness (1), choose generic last directions and apply the Gale argument below to prove this rank open nonempty. All entries of the artificial quotient map are rational on a basis-minor chart for S_j, so its nonzero minors are rank-open. Picking a different chart anywhere changes no intrinsic rank. The product of pure factor parameters in their respective B_j, with generic last factors, is irreducible. Thus (1), (2), (3) hold simultaneously for a genuine tuple; the artificial quotient calculation is then the actual tangent on that tuple. This is not a substitution of false tangent equalities at the chain witness.

In the quotient by the full S⊗C^c from last derivatives, an own mark indeed has all Q_j, and a foreign mark i contributes the image of a_i⊗B_j. Their independent B_j variations decompose the quotient across j, with A-direction variations only in native B_j. If c≥r, assign independent last directions: own contributes m_j+p, each foreign m_h, total L, giving dimension r(c+L)≤abc. When c≤r, fix j. If k_j≥c the block fills (generic last directions) and each indicated summand there is zero. Else quotient out the independent k_j owned last vectors, leaving t=c−k_j>0 and N=r−k_j≥t outside vectors. For a generic projected last tuple the cokernel corresponds, via Ψ(w_i)∈N_i, to the kernel of the Gale sum map ⊕_i N_i→Q_j*⊗C^{r−c}. At the chain witness N_i is the direct sum of the p foreign normal lines across chains. Thus that Gale sum decomposes into p scalar-column maps with full-spark lines and dimensions n_l=m_{j,l}+1. For each chain the grouped-coordinate Gale matrix witnesses rank min(N,n_l(r−c)), and these generic maximal rank conditions intersect across all j,l (for r=c the rank is trivially zero). This is exactly the previous symbolic two-factor proof applied to all chain components. Equivalently coker rank in chain l is max(0,N−(m_{j,l}+1)(r−c)), the claimed per-chain summand. This is exact at the artificial chain specialization, and a lower rank bound on the actual tuple drawn from the above common nonempty open.

## Uniform growing-width consequence

Let b=pD u+s, 0≤s<pD; use s of the chain widths u+1 and the others u. Put g=r−c, G=p(p+1)(D−1). In outer block j let t_j be the count of its big chains. Then the untruncated deficit for chain (j,l) equals

    G u + (p+1)(s−t_j)−p(D−1) − (m_{j,l}+1)g.

Here 0≤s−t_j≤p(D−1), so at g=G all deficits are nonpositive, and for g≤G−1 all are nonnegative whenever u≥2G−2+p(D−1)=(D−1)p(2p+3)−2, by m_{j,l}≤u+1. (For D=1, only the first range is needed.) Monotonicity covers all g≥G as well. Therefore under this sufficient bound and b≥pD the expected rank holds at r for every c. For each a fixed it covers arbitrarily large d of the form p(D−1) and b grows quadratically in D, without any finite residue checks. The all-rank conclusion for every c does not follow for a>3 from this sparse family of ranks; neighboring unproved ranks must still be considered.
