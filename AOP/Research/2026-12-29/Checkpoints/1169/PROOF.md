# Actual genuinely mixed t=h+2 perfect coefficient base for every odd h (noninteger reduced denominator h)

2027-01-01 JST. Symbolic first-order product-grid proof, no finite tensor seeds. Every odd h>=3, h+2 ordinary owners on format (h,h+2,2h), one actual radial direction, all-u exact. This is a true mixed Gale j=2 coefficient isomorphism at perfect raw auxiliary count, not inference from same-sign frame partition. Through vector extension, arbitrarily many free-strip blocks and ordinary perfect roots of unbounded reduced denominator h. Independent math audit requested; no all AOP or Lean claim.

## 1. Exact local parameters and coefficient target

Let h odd>=3, t=h+2 (odd>=5), M=t, N=2h>=t, L=M+N-2=3h. First owner count t, Gale relation dimension j=2. Put
   d=2L/h=6, H=L+d=3t, E=L-t=2t-6=2h-2.
For actual row/col product parameters alpha_i,beta_j, define incident monic polynomials
   F_i(X)=prod_{j=1..N,j!=i}(X-alpha_i beta_j)
          prod_{k=1..t,k!=i}(X-alpha_k beta_i),    i=1,...,t.
Each has degree L. We prove the square coefficient map
   ⊕_i C[X]_<6 -> C^2⊗C[X]_<3t,
      (L_i) -> sum_i a_i⊗ F_i L_i
is isomorphic on a genuine nonempty product/Gale parameter open. Both dimensions 6t. This is the required true mixed polynomial condition for the physical Gale conormal map, not just its raw row count.

## 2. Actual product deformation produces exact necessary moment equations

Take alpha_i=lambda_i equal all t-th roots of unity. Choose a_i=(1,lambda_i)^T (full row rank). Vary owner col parameters beta_i=1+s lambda_i^2 (i=1,...,t); extra cols beta_j=1 for j>t (allowed as a determinant specialization, not a distinct-product Vandermonde evaluation). Set Q(X)=X^t-1. At s=0,
   F_i(0,X)=Q(X)(X-lambda_i)^E.
Indeed row factors all N-1 roots lambda_i, col factors all lambda_k except lambda_i; quotient gives exponent N-2=E. 

Suppose new coefficient determinant is identically zero in s. It has nonzero rational kernel L_i(s,X) deg<6 over C(s). Normalize by common scalar s power so all coefficients formal power series and at least one nonzero at s=0. Write L_i^0(X)=L_i(0,X), not all zero. From s=0, after dividing common nonzero Q,
   P_r(X):=sum_i lambda_i^r (X-lambda_i)^E L_i^0(X)=0,    r=0,1.       (A)

Additional equations from original rational identity at EACH X=lambda_k, r=0,1, looking at first-order in s. For i!=k, F_i(0,X) has simple root lambda_k through col factor X-alpha_k beta_i. Its derivative in s at X=lambda_k equals
   -lambda_k lambda_i^2 Q'(lambda_k) (lambda_k-lambda_i)^E.
Other factor derivatives multiply that still-zero factor and make no contribution. For i=k, all N-1 row factors vanish at s=0 when X=lambda_k; hence derivative of their product is zero (N-1>=2). Also all F_i(0,lambda_k)=0, so derivatives of L_i do not contribute. Divide the identity coefficient by nonzero -lambda_k Q'(lambda_k); own i=k term of P_{r+2}(lambda_k) zero as E>0. We obtain
   P_2(lambda_k)=P_3(lambda_k)=0 for every k,
equivalently
   Q divides P_2 and P_3.                                      (B)
These are consequences of one actual physical deformation, not assumed independent arbitrary-parameter equations.

## 3. Fourier blocks reduce to exact finite difference of binomial coefficients

Write L_i^0(X)=sum_{l=0}^5 c_{i,l}X^l. For each l use invertible t×t Vandermonde moments m_{l,p}=sum_i lambda_i^p c_{i,l}, p∈Z/tZ. (Since t roots distinct, all original L_i^0 zero iff every moment zero.)
For coefficient k of P_r, the exact binomial expansion gives
   coeff_X^k P_r = sum_l (-1)^(E-k+l) binom(E,k-l) m_{l,(E-k+r+l) mod t}.
Out-of-range binomial zero. Degree P_r <= E+5 = 2t-1. Group equations by residue b=E-k+r mod t. For this block choose six unknowns z_l=(-1)^l m_{l,(b+l) mod t}. Put Z(X)=sum_{l=0}^5 z_l X^l and p_k=coeff_X^k (1+X)^E Z(X), for k=0,...,2t-1. The preceding coefficient is exactly (-1)^(E-k) p_k whenever residue b fixed. Thus (A) gives p_k=0 for both copies k=a,a+t of each of the TWO residues in
   I={ (E-b) mod t, (E+1-b) mod t }.
And (B), since reduction mod X^t-1 adds coefficients of k and k+t, gives
   p_a+(-1)^t p_(a+t)=0
for both of the TWO disjoint residues in
   B={ (E+2-b) mod t, (E+3-b) mod t }.
Here I and B disjoint because t>=5. The remaining residues form C={0,...,t-1}\(I∪B), of cardinality c=t-4=h-2 positive and ODD. This argument is valid for wrapped residue intervals, no assumed nonwrap.

Define q_k=(-1)^k p_k, the coefficients of (1-X)^E Z(-X). Conditions become:
   q_a=q_(a+t)=0 for a∈I,
   q_a+q_(a+t)=0 for a∈B,
   both copies free for a∈C.
Furthermore the polynomial sum_k q_k X^k vanishes to order E at X=1, so
   sum_k (k)_r q_k=0, r=0,...,E-1
where (k)_r falling factorial, a basis of polynomials in k of degree<E. Number of free q variables after I,B conditions is 2c+2=2t-6=E. We prove this square moment matrix injective by its dual.

## 4. Exact dual nonsingularity using odd sign and monotone ratio

If the square moment map on that q-space were singular, there would be nonzero polynomial f(x) of degree<E (linear combination of falling factorial rows) annihilating all its free-coordinate basis vectors. Therefore
   f(a)=f(a+t)=0 for every a∈C,
   f(a)-f(a+t)=0 for every a∈B.
The 2c free roots are distinct. Factor
   W(x)=prod_{a∈C}(x-a)(x-a-t),
   f(x)=W(x) g(x).
Since deg W=2c=E-2, deg g<2. For each B residue k, W(k),W(k+t) nonzero (disjoint C), and
   g(k)=R(k) g(k+t),
   R(k)=W(k+t)/W(k)
        =prod_{a∈C} (k-a+t)/(k-a-t).
For every real k∈[0,t-1] and each a∈C, t+k-a>0 and t-k+a>0. Since c odd, R(k)=-r(k) at the B nodes, where
   r(x)=prod_{a∈C} (t+x-a)/(t-x+a)
is positive strictly increasing on the entire real interval [0,t-1] (each factor strictly increasing, derivative 2t/(t-x+a)^2>0, and c>=1). This continuous expression valid even at a∈C by cancellation; we only use B nodes. If g were nonzero constant, g(k)=-r(k)g(k+t) impossible. Otherwise g(x)=b'(x-z), b'!=0 (complex z allowed), and each of the TWO distinct B integers k imposes
   z=k+t*r(k)/(1+r(k)).
The right-hand side is real strictly increasing in k on [0,t-1]. It cannot equal same z at two distinct k. Thus g zero, contradiction f nonzero. No numerical estimates or modular samples are used. Square moment map injective.

Apply this to EVERY residue b: all q_k zero, hence p_k zero, so Z zero (nonzero factor (1+X)^E), hence all its six z_l zero. All Vandermonde moments zero, all L_i^0 zero, contradiction normalization. This proves original determinant nonzero over C(s). At some complex nonzero s the genuine actual product coefficient map is iso.

## 5. Actual marked rank and repeated extension

The determinant polynomial is in actual alpha_i,beta_j,a_i and nonzero by §2-4. Hence its nonempty rank-open intersects the distinct offdiag-product open in irreducible full nonzero row/column parameter space with generic Gale A full row rank and actual owner first marks nonzero. Distinctness is nonempty independently because all ordered cell products are distinct formal monomials. Every such A is realized by choosing a basis of ker A as h×t first owner matrix; generic nonzero owner columns possible (at chosen Vandermonde A, no coordinate vector lies in A row span since t>=5 and degree-one polynomial cannot vanish at t-1 distinct lambdas). No use of repeated special beta in actual scalar Lagrange kernel.

Physical consumption is precisely the previously proven Gale/product-grid reduction: index actual independent ordinary core centers (i,i), choose first vectors spanning h with relation A. Ordinary first-axis arms kill those diagonal cells in all h conormals. Remaining P=MN-t cells Ω see actual common radial powers alpha_i^s,beta_j^s. At u=P-H=t(2h-4)=2t(h-2)>=0, their scalar kernel is Lagrange-weight isomorphic to C[X]_<H (all products distinct). Owner contraction conormal tuples are subject to the two Gale relations, and each owner vector must vanish on its own row/col, equivalent to membership in F_i C[X]_<d. Therefore actual full conormal exactly kernel of the just-proven coefficient iso (dimension0). Raw count at this u equals ambient since h d=2L and hP-tL-hu=0. Removing/appending true auxiliary marks proves all-u exact.

The dependency vector extension source /tmp/aop-vector-gale-product-polynomial-perfect-extension-20270101.t5b58B/PROOF.md SHA de5ea4e668c0c46de80d1196cfbd4151f0f808764e734d8156e8ebd85a7894cc applies to this actual product determinant base. It adds h free row/col coordinates in arbitrary split, increasing L by h,d by2, using true Gale jet iso and valuation. Thus for h odd>=3, actual (h,A,B;t=h+2;u,0,0) has generic expected rank for all u whenever A>=h+2, B>=2h (or swapped), A+B-2=k h with integer k>=3. Indeed total added labels over base is (k-3)h, arbitrary assigned axes; exact critical u nonnegative as above. Includes true mixed cases without same sign partition.

## 6. Ordinary perfect unbounded odd denominator consumer

For such A,B, sorted after swapping if needed, choose an integer C>=max(A,B) with h|C and
   C=h A B/(h+2) - A-B+2.
Then S=A+B+C-2=h A B/t, R=ABC/S=(C/h)t integer, ell=AB/S=t/h=1+2/h (reduced denominator h because h odd). Split C into C/h width-h slabs, each owning t true ordinary tangents, exterior owners give exactly R-t genuine first-axis auxiliaries per slab. Local raw = t(h+A+B-2)+h(R-t)=hAB by C identity; §5 actual marked exact full rank. Each slab's rank open pulls back nonempty to common supported physical parameter space (all needed actual own/exterior core labels freely variable), finite intersection nonempty. Parent full at perfect R, all ordinary ranks by removal/appending via universal bound. Example infinite family for every odd h>=3, integer k>=3:
    A=h+2, B=(k-1)h, C=h[(k-1)h-k].
Here A<=B<=C (h>=3,k>=3 give C/B=h-k/(k-1)>1), C multiple h, all arithmetic exact. At h>=5 reduced denominator exceeds earlier q<=4 results; no external novelty statement. In particular this is genuinely mixed: for coprime h,2 and L=kh, group widths floor/ceil(h/2) have opposite critical signs, so prior equal-frame population split cannot alone prove it. This proof supplies the actual coefficient base rather than relying on an old unrelated radial witness.

Remaining: no assertion for arbitrary j>=3, other shape ranges A,B<h+2 or B<2h, nonperfect density, or all AOP. No finite tensor seeds, all proofs symbolic over C. Independent review requested of exact first derivative moment equations, wrapped Fourier blocks, dual monotone argument, and actual common physical rank consumption.
