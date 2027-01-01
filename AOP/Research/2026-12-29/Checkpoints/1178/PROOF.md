# General nonperfect product/Gale extension from a perfect actual base: all free strip counts

2027-01-01 JST. Symbolic arbitrary h,j and arbitrary final partial strip. Generalizes perfect h-block extension and exact mixed odd-total bases to ALL additional row/col free coordinates, including noninteger local raw thresholds. No finite tensor seeds; no missing base inferred. Independent math audit requested. No universal AOP or Lean claim.

## 1. Exact coefficient extension with arbitrary rectangular jet rank

Let t=h+j (h,j>=1). Fixed actual coefficient base F_i monic deg L0, nonzero constants, columns a_i∈C^j, and positive integer d0 with h d0=j L0. Assume genuine isomorphism
   T0: ⊕_i C[X]_<d0 -> C^j⊗C[X]_<L0+d0,
        (A_i) -> sum_i a_i⊗ F_i A_i.
Let g>=1 additional incident factors represented by monic G_i(Y) deg g, G_i^s(X)=s^g G_i(X/s). Let a>=0 integer degree increment (scalar a; separate notation from Gale column a_i). New map uses L_i∈C[X]_<d0+a, target C^j⊗C[X]_<L0+d0+g+a, outputs sum a_i F_i G_i^s L_i. We prove its rank over C(s) is at least
   j(L0+d0) + rank(J),
where
   J: ⊕_i C[Y]_<a -> C^j⊗C[Y]_<g+a,
        (W_i) -> sum_i a_i⊗G_i(Y) W_i.
Thus if J has min(source,target) rank, new map also maximal because base contributes full square dimension j(L0+d0)=t d0. This is true both injective and surjective cases.

Proof. Split each L_i=U_i+X^a A_i with deg U_i<a,deg A_i<d0. Output HIGH rows degrees g+a...L0+d0+g+a−1, total vector dimension j(L0+d0); LOW rows degrees0...g+a−1. On A_i space at s=0, G_i^0=X^g and HIGH block equals X^(g+a) T0(A), hence square invertible. Its inverse is analytic formal power series at s=0 (nonzero determinant constant). If a=0 there are no U_i, high minor suffices for stated rank. For a>=1, parameterize low inputs by free W_i(Y)=sum_{l<a} w_{i,l}Y^l and choose literal rational U_i(X)=sum_{l<a} s^(-l) w_{i,l}X^l. Solve uniquely for A_i(s,X) cancelling all HIGH output of these U_i using the high block inverse. Every A_i coefficient Laurent pole order at most a−1, since high coefficients polynomial in s and inputs have poles at most a−1. Substitute X=sY into the corrected output, divide by s^g:
   sum_i a_i F_i(sY) G_i(Y) [W_i(Y)+s^a Y^a A_i(s,sY)].
Each bracket tends coefficientwise to W_i(Y): every coefficient of s^a A_i(s,sY) has order>=1, even after substituting X=sY. F_i(sY) tends to nonzero F_i(0). Output corrected high rows identically zero, hence only LOW polynomial remains. Scaling LOW row of old X-degree k by s^(k-g) is invertible over C(s) and gives exactly this substituted divided output. Limit its coefficient map is J composed with invertible per-owner scalar F_i(0). Therefore nonzero minor of J remains nonzero over C(s), and LOW rank on HIGH kernel ≥rank(J). Together HIGH independent j(L0+d0) rows, proves actual rank lower. No assumption of independent corrected jets or unverified transversality; the high inverse and explicit order bound suffice.
All rank conclusions over C(s) imply nonzero coefficient minors polynomial in s in original map after clearing allowed operations; choose generic complex nonzero s. 

## 2. Generic jet map maximal for all partial g<=h, g+a<=t

We prove for integers 1<=g<=h, 0<=a<=t-g, the generic actual jet coefficient map J for G_i(Y)=(Y−beta_i)^(g_r)(Y−alpha_i)^(g_c) with g_r+g_c=g has maximal rank min(t a,j(g+a)). It suffices to show at one specialization alpha_i=beta_i=lambda_i (all tth roots of unity), and specific full-row-rank Gale columns. The map determinant/minor polynomial in actual parameters then nonzero. If a=0 domain zero. Assume a>=1.

Choose j distinct exponents
   b_r=floor(r t/j), r=0,...,j−1
and Gale columns a_i=(lambda_i^(b_r))_r. Fourier rows distinct, hence full row rank. G_i(Y)=(Y−lambda_i)^g. Write W_i(Y)=sum_(l<a) w_{i,l}Y^l; moment transform M_(l,p)=sum_i lambda_i^p w_{i,l}, p∈Z/tZ, invertible t×t for each l. Output component r, degree k=0,...,g+a−1:
   sum_l (-1)^(g-k+l) binom(g,k-l) M_(l,(b_r+g-k+l) mod t).
Group by residue s=b_r+g−k modt. Unknowns in a block s are exactly the a moments M_(l,(s+l) modt), one for each l=0,...,a−1. Row signs (-1)^(g-k) and column signs (-1)^l harmless; each block matrix consists of rows binom(g,k-l) with 0<=k<=g+a−1. Since g+a<=t, for each r at most one k in range per s; because b_r distinct modt, all such k distinct. Number n_s of rows is # b_r in cyclic interval of g+a residues from s-g to s+a-1. Balanced exponents b_r=floor(r t/j) have every consecutive length ell interval containing floor(j ell/t) or ceil(j ell/t) labels: extend r over all integers, b_(r+j)=b_r+t, and b_r∈[b,b+ell) iff r∈[b*j/t,(b+ell)*j/t), yielding floor/ceil integer count. Hence
   n_s ∈ {floor(j(g+a)/t), ceil(j(g+a)/t)}.

Every such distinct-row binomial block has rank min(n_s,a). Proof by nonintersecting lattice paths (same graph/path determinant cancellation as prior perfect vector extension, source heights column l, sink heights selected k, time g, step stay/rise by1). If n_s>=a choose any a rows sorted k_i, i=0,...,a−1. Since 0<=k_i<=g+a−1 distinct increasing, i<=k_i<=g+i; shifts k_i-i nondecreasing integers in[0,g]. Take columns l_i=i, paths from heights l_i to k_i rising at first k_i-l_i steps; larger index starts higher and rises at least as many steps, so paths stay vertex-disjoint. Thus this minor positive by sign-reversing intersection cancellation, nonintersect families identity because heights cannot reverse without meeting. If n_s<a (and n_s>0), use all sorted rows k_i, i=0,...,n_s−1, choose columns
   l_i=min(k_i, a−n_s+i).
These are strictly increasing as minima of two strictly increasing integer sequences; all in [0,a−1] and nonnegative. Since k_i<=g+a−n_s+i, shifts k_i-l_i in[0,g], nondecreasing (max(0,k_i−(a−n_s+i))). Same disjoint paths give positive minor. Empty block harmless. This proves block rank exactly.

If j(g+a)>=t*a then average row count>=integer a, so each n_s>=a and all source moments independent; if <=, all n_s<=a and every block row independent. Thus J rank min(actual source,target). The specialization alpha=beta is used only for jet determinant nonempty open; the old base need not use same. This includes perfect g=h,a=j as another direct proof of jet iso (prior proof retained).

## 3. Genuine physical product induction and nonperfect final degrees

Let t=h+j actual ordinary owners, M,N>=t; core incident F_i product over own row/col excluding own matched diagonal, all nonzero parameter constants. Suppose perfect base actual T0 iso as in §1 on some dimensions M0,N0>=t, with L0=M0+N0-2,d0=jL0/h integer, true nonempty coefficient open in actual independent row/col parameters and full-rank Gale. This is explicit required hypothesis, not deduced from unrelated actual auxiliary witnesses.

Add g extra coordinates with any split g=g_r+g_c between row and col. Specialize each new coordinate parameter to scalar s so for owner i exact multiplicative factors are (X-s beta_i)^(g_r)(X-s alpha_i)^(g_c) (actual incident new roots). Old determinant iso open intersects generic jet rank open of §2, both on same irreducible actual alpha,beta,a parameter space; old parameters chosen in intersection, then §1 nonzero s yields actual new coefficient minors. Distinct products imposed at final unrestricted product open, not at repeated-parameter determinant specialization. Can also impose true Gale rank and nonzero actual first-vector columns simultaneously (generic open); literal Gale realization as kernel basis. 

For full blocks g=h, choose a=j, §2 gives square jet iso and §1 new perfect coefficient iso, repeat. For final remainder 0<g<h choose BOTH
   a_- = floor(jg/h), a_+ = ceil(jg/h)
(up to j), so g+a_±<=t, and §2 yields generic maximal jet for each; intersect both coefficient rank opens in new true parameter domain. New L=L0+g after all full blocks, d_±=d0+a_±. These are floor/ceil(jL/h); at d_- new map injective (t d_-<=j(L+d_-)), at d_+ surjective (opposite sign). If jg/h integer, same values give new perfect iso. Thus arbitrary added coordinates TOTAL, NOT ONLY multiples h, with exact literal physical column and row counts and both adjacent criticals.

## 4. Actual radial rank at all u

Let P=MN-t all core cells except owner diagonals, common actual conormal scalar kernel dimension H=P-u for u actual first-direction pure radial fibers. As in previous actual Gale/product proof, choose actual distinct products alpha_i beta_j on Omega and radial powers, Lagrange weights identify common scalar kernel with C[X]_<H. Ordinary owner first contraction row/col vanish precisely F_i C[X]_<d with d=H-L; actual Gale relations map to C^j⊗C[X]_<H. Actual conormal dimension equals kernel dimension exactly, all same physical marks. Raw room D0=h MN - t(h+L)=hP-tL≥0 for h>=2,M,N>=t (at M=N=t gives t(h-2)(t-1)>=0, each increment increases). 
At u_U=ceil(D0/h)=P-L-floor(jL/h), H=L+d_-, injective map gives actual ambient full. At u_L=floor(D0/h)=P-L-ceil(jL/h), H=L+d_+, surjective gives actual conormal dimension t d_+−jH=h d_+−jL equals expected raw deficit. Both u nonnegative, <=P, H>=L. Generic actual marked rank thus expected at adjacent critical u, and deleting/adding aux gives all u. 

In particular consume exact arbitrary-j odd-total mixed perfect coefficient base source /tmp/aop-arbitrary-gale-odd-total-perfect-mixed-base-20270101.pN7T3M/PROOF.md SHA f01d502f50d6617c4da735d1d38f89a9134d011979106c02a638688e12e07e84. For every h>=2,h>j>=1,h>=2j-2,h+j odd, actual marked (h,M,N;t=h+j;u,0,0) exact all u for every M>=h+j,N>=2h-j+2 (or swap), no divisibility condition. Earlier extension required L multiple h; this removes it by genuine adjacent rank proof. Perfect ordinary consumers still require their own exact root population arithmetic; arbitrary nonperfect ordinary formats not automatically closed. For even total h+j, missing perfect product base still unresolved in general (separate equal split or projection possible; no inference here). 

No finite computation or generic guessed jet intersections. Independent audit requested of high elimination with X^a shift and explicit Laurent order, balanced Fourier block counts, lattice path full minors, actual common rank-open intersection, adjacent physical conormal and raw counts.
