# Universal low-density 1<t/h<2 mixed product/Gale base, arbitrary h,j and parity, via sufficiently many free columns

2027-01-01 JST. Exact general k0 extension of preceding all-parity h>=3j-2 mixed-base source /tmp/aop-arbitrary-gale-all-parity-free-beta-mixed-base-20270101.1TtJnl/PROOF.md SHA f62fc8df0456d44e2be0ba7c80c19250d556673479985842b57b03dbba7dfcb6. Here no h>=3j-2 assumption: every h>j>=1 (h>=2) at a concrete symbolic large-enough core threshold. All parity, not finite h/j sweep. Actual mixed coefficient determinant, physical marked all-u and perfect ordinary root consumers. Independent audit requested. No complete AOP / Lean claim.

## 1. Exact general dimensions

Let h>j>=1,h>=2, t=h+j, c=h-j=t-2j>0. Choose ANY integer k0>=2 with
   (k0-1)c >= t-2.                                 (Gate)
In particular choose explicit minimal k0=1+ceil((t-2)/(h-j))=2+ceil(2(j-1)/(h-j)). Define
   M=t, N=k0 h-t+2, L=M+N-2=k0 h, d=k0 j,
   H=L+d=k0 t, E=L-t=(k0-1)t-k0 j
     = (k0-1)c+(k0-2)j,
   q=N-t=E-(t-2)>=0.
The gate and k0>=2 imply E>=t-2, hence N>=t, as required for independent ordinary core marks. Target true product/Gale coefficient iso
   ⊕_(i=1..t) C[X]_<d -> C^j⊗C[X]_<H,
        sum a_i⊗F_i L_i
with degree L literal owner-incident F_i, both dimensions k0 j t. Perfect raw h d=jL.

## 2. Same genuine product first-order mechanism, exact k0 parameters

Choose actual alpha_i=lambda_i all tth roots unity, a_i=(lambda_i^r)_{r=0..j-1}, owner beta_i=1+s lambda_i^j, q extra col params b_f. Put Q=X^t-1 and Ψ=(X-1)^(t-2)∏_{f=1}^q(X-b_f), degree E. For i-th owner incident polynomial
   F_i(X)=prod_{l=1..N,l!=i}(X-alpha_i beta_l) prod_{r=1..t,r!=i}(X-alpha_r beta_i),
indeed F_i(0,X)=Q(X) lambda_i^E Ψ(X/lambda_i): t-1 equally collapsed owner row factors, q free factors, col Q/(X-lambda_i). Exactly as prior source §2, normalized hypothetical nonzero rational kernel L_i(s,X) yields nonzero L_i^0 at s0 satisfying
   P_r(X):=sum_i lambda_i^(r+E) Ψ(X/lambda_i) L_i^0(X)=0    r=0,...,j-1,
   Q | P_r for r=j,...,2j-1.
For completeness second assertion is exact first derivative at X=lambda_k: for i!=k col factor X-alpha_k beta_i yields derivative -lambda_k lambda_i^j Q'(lambda_k) lambda_i^E Ψ(lambda_k/lambda_i); other derivatives multiply its root0. For i=k all t-1 owner row factors zero at s0, derivative product zero since t>=3; every F_i(0,lambda_k)=0 so no L_i' terms. Divide by nonzero -lambda_k Q'(lambda_k), own term zero since Ψ(1)=0. This yields all P_{r+j} roots lambda_k and hence Q divisibility. Arbitrarily repeated special beta only for showing coefficient determinant nonzero, never actual radial Vandermonde evaluation.

## 3. General number of Fourier periods; rigorous common beta choice

Degree each P_r<=E+d-1=(k0-1)t-1. Fourier coefficient transform exactly as prior source §3:
   L_i^0=sum_{l<d} c_{i,l} X^l,
   m_(l,p)=sum_i lambda_i^p c_{i,l}, p mod t.
For residue b of r+E-outputdegree, set z_l=m_(l,(b+l) modt), Z=sum z_l X^l, p_n=coeff_X^n Ψ(X)Z(X); every relevant output coefficient exactly p_n (no alternating sign since Ψ coeffs already actual signs). 
For I=j residues {E-b,...,E+j-1-b} modt, all p_(a+ut)=0 at each a∈I and u=0,...,k0-2 (each of k0-1 periods), because zero P_r. For B=next j residues E+j-b..E+2j-1-b modt, divisibility by X^t−1 gives SUM over all those periods equal0:
   sum_(u=0..k0-2) p_(a+ut)=0, a∈B.
I,B disjoint since h>j (2j<t); C=complement size c>0. Each C copy free, each B residue k0-2 free coefficients, all I zero. Define V_b coefficient-polynomial space of length (k0-1)t satisfying exactly these conditions; dim (k0-1)c+(k0-2)j=E, as computed. This also handles k0=2 (one period, B then forced zero).
Actual ΨZ in V_b has root1 multiplicity t-2. Those first t-2 moment evaluations independent on V_b: if linear dependence, dual nonzero polynomial f(k) degree<t-2 annihilates all coefficient basis vectors, hence vanishes on all (k0-1)c individually free DISTINCT C-copy coordinates (a+u t), count at least t-2 by gate. Impossible. Therefore K_b=V_b∩{ord_1≥t-2} exact dimension E-(t-2)=q, for ALL t residues b.
Choose q extra actual beta params b_f one by one, common to every block. If dimension remains positive for each current K_b, take one nonzero polynomial from each and choose new nonzero complex b_f (not1, not prior choices) avoiding all finitely many roots of those t polys. Then evaluation at b_f is nonzero functional on EVERY current block, each loses exactly1 dimension. Induction q steps leaves zero in all blocks (q=0 immediate). For this same actual common free col tuple, ΨZ belongs V_b and vanishes at root1 as well as every extra b_f, hence ΨZ=0 and Z=0. Each t Fourier moment vector m_(l,p) zero because as b ranges all residues p=b+l covers all; Vandermonde invertible => L_i^0 all zero contradiction. Thus actual square coefficient determinant not identically zero over C(s), genuine nonempty parameter rank open.

This is a symbolic existence construction over C, not testing large finite matrices, not assumed generic independent polynomial coefficients, and not different beta labels per residue. Finite t here is an arbitrary parameter of the theorem, not a dimension-by-dimension proof enumeration.

## 4. Physical rank, arbitrary extra free strips, ordinary perfect root

Same actual Gale+Lagrange reduction and product open argument as preceding source: all true row/col parameters nonzero, offdiag products distinct imposed only AFTER determinant nonzero. Distinct formal monomials give nonempty open; rank-j A and nonzero actual h×t owner columns generic (Vandermonde row span cannot contain e_i since degree<j<t-1 and t-1 other distinct lambdas). Common irreducible parameter opens intersect. Literal matched ordinary core owner row/col centers; true first vectors basis of ker A; actual scalar radial powers over all nonowner-diagonal cells identify K=P_<H via weighted Lagrange; owner row/col restrictions precisely F_i P_<d, Gale relations true. At u=P-H (P=MN-t=t(N-1)) raw room zero since h d=jL. u>=0 as h>=2,M,N>=t gives raw D0=hP-tL>=0 at independent owner base and all bigger widths. Actual conormal kernel of coefficient iso zero; delete/append radial aux proves expected rank all u.

Consume arbitrary nonperfect vector strip extension source /tmp/aop-vector-gale-product-polynomial-nonperfect-strip-extension-20270101.Ap7rO3/PROOF.md SHA 5e7b45df65c3aae54f757f43e45905f74e42547c3b4f7d1da2f9dacdf0649845 (also perfect full h-block source de5ea4...): actual core dimensions A>=t=h+j, B>=N=k0 h-t+2 (or swap), any added labels in both axes, every u>=0; no extra divisibility. Full h blocks preserve perfect product iso; final g<h both adjacent true radial counts from exact jet max-rank. Thus for ALL h>j>=1 the actual low quotient 1<t/h<2 marked family has explicit symbolic (not eventual unknown) core threshold. At j=1 choose k0=2 (head M=N=h+1), q=0, derivative and moment argument reproduces all-width head product coefficient iso, with nonperfect extension arbitrary strips. Previously narrower reciprocal and partial fraction frame proofs retained; no external novelty claim.

Perfect ordinary root consumer if C=hAB/(h+j)-A-B+2 integer >=max(A,B), h|C: split C into C/h h-slabs each t owners, common actual core label spaces, outside u=R-t (R=t C/h), local raw full hAB. Rank opens intersect on real supported actual labels over C; parent full at perfect rank R, delete/append all ranks. Explicit infinite family for any h>=3,h>j>=1, integer k>=k0:
   A=t=h+j, B=k h-t+2, C=h(B-k).
A<=B by gate; C>=B follows (h-1)B-hk = k h(h-2)-(h-1)(t-2)>=2h(h-2)-(h-1)(2h-3)=h-3>=0 (since t<=2h-1,k>=2). C multiple h, density ell=t/h=1+j/h, reduced denominator h/gcd(h,j). h=2,j1 base marked valid, only impose C>=B separately if sorted root desired. This constructs ordinary perfect ALL-rank families across every rational density strictly between1,2 with arbitrary reduced denominator (e.g. gcd(h,j)=1), not all prescribed aspects at that density. For perfect A/B satisfying smaller width than threshold, or ordinary nonperfect target, further arithmetic/geometry required.

No claim j>=h (density>=2), M/N not reaching threshold, arbitrary other-axis aux, full ordinary nonperfect classification or global AOP. No Lean. Previous all-parity k0=3 source retained unchanged and is exact special case. Independent mathematical audit requested of general k0 period count/gate dimensions, common extra-root choice, actual coefficient consumer and root arithmetic.
