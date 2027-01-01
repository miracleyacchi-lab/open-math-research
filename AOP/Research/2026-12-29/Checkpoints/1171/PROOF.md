# Actual j=3 mixed perfect coefficient base for every even h>=4

2027-01-01 JST. Symbolic extension of odd-width j2 mixed proof. Every even h>=4, t=h+3, local (h,h+3,2h-1) true ordinary+single-direction radial generic expected rank for all u. Actual mixed first-order Gale/product determinant, no unrelated aux witness, no finite seeds. Through proven vector extension, arbitrary h-sized free strips and ordinary perfect roots. Independent review requested; no complete AOP or Lean claim.

## 1. General first-order and Fourier/moment reduction (j variable)

This is the exact same reduction as j2 source /tmp/aop-two-gale-odd-width-perfect-mixed-base-20270101.8iTYd4/PROOF.md SHA e2041123995a5bc87d2ee0d60c2a9ff80ff605699b79c0bd12fc443c2e0b3942, expanded with parameters below, not an extrapolation of its final j2 dual proof.

Let j>=1, h>=2 with h>=2j-2 and h>j (for current use j=3,h even>=4), t=h+j, M=t,N=2h-j+2>=t, L=M+N-2=3h, d=3j,H=L+d=3t,E=L-t=2t-3j. Need actual coefficient iso
   ⊕_i C[X]_<d -> C^j⊗C[X]_<H,
       (L_i) -> sum_i a_i⊗F_i L_i
with physical incident F_i degree L, dimensions td=jH.

Choose owner row alpha_i=lambda_i all t-th roots of unity, Gale columns a_i=(1,lambda_i,...,lambda_i^(j-1)), owner beta_i=1+s lambda_i^j, all extra col beta=1. With Q=X^t-1, at s=0, F_i=Q(X)(X-lambda_i)^E as row contributes N-1 factors and col Q/(X-lambda_i). Assume determinant identically zero in s; nonzero rational kernel L_i(s,X) deg<d normalize all coeff series at0, at least one nonzero there. Set L_i^0=L_i(0,X), P_r(X)=sum_i lambda_i^r(X-lambda_i)^E L_i^0. At s=0 divide Q:
   P_r=0 for r=0,...,j-1.
Evaluate original identity at X=lambda_k and take first derivative: for i!=k only the col factor (X-alpha_k beta_i) has a simple root there, derivative -lambda_k lambda_i^j Q'(lambda_k)(lambda_k-lambda_i)^E. For i=k all N-1 row factors vanish, derivative0 (N-1>=2); derivatives of L_i vanish against F_i(0,lambda_k)=0. Thus nonzero scalar division gives P_{r+j}(lambda_k)=0 all k,r, i.e.
   Q|P_r for r=j,...,2j-1.

Every P_r degree<=E+d-1=2t-1. Write coefficients of L_i^0 by c_{i,l}, l=0,...,d-1 and moments m_{l,p}=sum lambda_i^p c_{i,l}, p mod t. Their Vandermonde invertible for each l. Group coefficient equations by b=E-k+r mod t, set z_l=(-1)^l m_{l,(b+l) mod t}, Z(X)=sum z_l X^l, p_k=coeff_X^k (1+X)^E Z(X). Exact binomial expansion yields coeff P_r=(-1)^(E-k) p_k in this residue block. A zero polys enforce p_a=p_(a+t)=0 for residue set I={E-b,...,E+j-1-b} mod t, size j. Divisibility Q on next polys enforces p_a+(-1)^t p_(a+t)=0 for B={E+j-b,...,E+2j-1-b} mod t, size j disjoint I since 2j<t (h>j). Remaining C cardinality c=t-2j=h-j. For q_k=(-1)^k p_k, the polynomial (1-X)^E Z(-X) gives moments sum_k (k)_r q_k=0 r=0,...,E-1 (vanishes to order E at X1). Its coefficient constraints are q_a=q_(a+t)=0 for I, q_a+q_(a+t)=0 for B, C both copies free. Free q space dimension 2c+j=2t-3j=E. By square dual invertibility, enough to show NO nonzero f degree<E with f(a)=f(a+t)=0 for C and f(k)=f(k+t) for k∈B. Factor W(X)=prod_{a∈C}(X-a)(X-a-t), f=Wg, deg g<j. At B nodes k,
   g(k)=R(k)g(k+t), R(k)=prod_{a∈C}(k-a+t)/(k-a-t).
We prove nonsingularity of this dual FOR j=3 and h even>=4 next. No assertion of general j from this reduction alone.

## 2. Exact j=3 monotone/strict convex mean theorem (odd t)

Now j=3,h even>=4. Then t=h+3 odd, c=h-3 positive odd. For every k∈B, R(k)=-r(k), where
   r(x)=prod_{a∈C}(t+x-a)/(t-x+a)
is positive and smooth strictly increasing on the entire real [0,t-1] (all factors and denominators positive, individual derivatives>0). Let p(x)=r/(1+r)∈(0,1), p'>0, and define
   m(x)=x+t p(x),
   f_2(x)=x²+p(x)(2 t x+t²).
The dual equation g(k)+r(k)g(k+t)=0 is equivalent to a weighted mean equal zero:
   (1-p(k))g(k)+p(k)g(k+t)=0.
For constant nonzero g impossible. For degree1, weighted mean is linear in m(k), with m'(x)>0, impossible at two distinct nodes. For degree2, writing g(x)=a x²+b x+c' with a!=0 (complex okay), weighted mean =a f_2(k)+b m(k)+c'. We show f_2 as function of m is strictly convex on entire interval; three distinct k (B size3, any wrap ordering) yield three points not collinear even over C.

Let z=t p'>0 and ell=log r. Then m'=1+z, m''=t p''. Direct derivatives
   f_2'=2x+2t p+(2t x+t²)p',
   f_2''=2+4t p'+(2t x+t²)p''.
Hence numerator of d²f_2/dm² equals
   f_2'' m' - f_2' m''
     = 2+6z+4z²+t²(1-2p)p''.
Denominator (m')³ positive.

For each factor of r, with y=x-a, |y|<t,
   d/dx log[(t+y)/(t-y)] = 2t/(t²-y²)>0,
   second derivative =4t y/(t²-y²)².
Its absolute value is at most the square of first derivative since |y|/t<1. Summing over nonempty C yields ell'>0, |ell''|<=sum (individual first derivative)² <=(ell')². Also p'=p(1-p) ell', p''=p(1-p)[(1-2p)(ell')²+ell''] by direct differentiation. Put v=1-2p, |v|<1. Then
   t² v p'' >= t² p(1-p) (v²-|v|)(ell')².
Since z²=t² [p(1-p)]² (ell')² and
   (|v|-v²)/(p(1-p))=4|v|/(1+|v|)<=2,
this term >= -2z². Therefore the convex numerator >=2+6z+2z²>0. Strict convexity proven with exact inequalities. Thus no nonzero degree<3 g solves all B equations. (A complex affine equation on three real noncollinear points would imply vanishing real 3×3 determinant, impossible.)

Consequently every dual polynomial f zero, every square moment map injective, every Z zero (since (1+X)^E nonzero factor), every coefficient moment zero, all L_i^0 zero contradiction. The ACTUAL product/Gale coefficient determinant nonzero over C(s). This proof handles h=4,t7,c1 without threshold; no numerical rank samples.

## 3. Actual rank and genuine ordinary consumers

At some complex parameter s nonzero coefficient determinant true; it gives a nonempty open in actual independent alpha,beta,a. Distinct product monomial open and rank-j Gale plus actual nonzero first owners open intersect nonempty in same irreducible parameter domain, exactly as j2 source. Gale A rank3 at lambda Vandermonde, no coordinate vector in row span (degree2 polynomial cannot vanish on t-1>=6 distinct roots unless zero), so kernel basis realizes nonzero owner vectors. Actual radial Lagrange representation only consumed on distinct-product open, not special repeated beta witness. At physical u=P-H with P=MN-t=t(2h-2), H=3t,
   u=t(2h-5)>=0.
The actual rank-full conormal is precisely the kernel of iso from §1, via true ordinary row/col owner contraction and common Gale relations; actual raw matches ambient by h d=3 L. Remove/append radial aux to prove expected all u.

Dependency vector extension /tmp/aop-vector-gale-product-polynomial-perfect-extension-20270101.t5b58B/PROOF.md SHA de5ea4e668c0c46de80d1196cfbd4151f0f808764e734d8156e8ebd85a7894cc extends this actual product coefficient base by h extra free row/col labels per step in arbitrary split, increasing L by h,d by3. Thus all even h>=4, A>=h+3,B>=2h-1 (or swapped), A+B-2=k h (k>=3), actual marked (h,A,B;t=h+3;u,0,0) expected rank all u. Base t,2h-1 with any (k-3)h additional coordinates consumed exact. Perfect ordinary consumer C=h A B/(h+3)-A-B+2 integer >=max(A,B), h|C, uses C/h width-h slabs each owning t ordinary points, exterior u=R-t, R=t C/h, actual raw local full, common nonempty rank opens (same as j2). Then full ordinary at perfect R and all ranks by removing/appending.

Example infinite family h even>=4, integer k>=3:
   A=h+3, B=(k-1)h-1, C=h[(k-1)h-1-k].
A<=B (at h4,k3 equality7), B<=C (C/B=h-(k h)/B>1 for all h>=4,k>=3, equivalently (h-1)[(k-1)h-1]>=kh; minimum h4,k3 gives 21>=12 and growth), C multiple h. Reduced ell=(h+3)/h has denominator h/gcd(h,3); unbounded, in particular h even coprime3 gives h (>=8 new relative q<=4). When gcd(h,3)=1 and L multiple h, unequal 3-group frame split has mixed signs, so this is actual mixed proof, no external novelty claim. General j>=4 or j3 odd h not covered by convex argument; no general dimensions or AOP claim.

All symbolic; no finite seed or duplicate replay. Independent audit requested of common first-order Fourier reduction, convex numerator/inequality and actual rank consumption.
