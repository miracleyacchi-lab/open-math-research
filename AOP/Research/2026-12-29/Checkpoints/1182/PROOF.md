# All-parity genuine mixed perfect Gale base by actual free-column root evaluations

2027-01-01 JST. New symbolic actual product coefficient isomorphism for arbitrary h,j under h>=3j-2, including EVEN owner totals and coprime odd h,j. Uses free physical beta label parameters to replace parity-specific dual sign problem by independent evaluations. No finite tensor seeds or dimension sweep. Exact marked/ordinary perfect consequences via previously proved extension. Independent audit requested. No universal AOP or Lean claim.

## 1. Exact dimensions and actual determinant target

Let h>=2,j>=1,h>=3j-2 with h>j (for j>=2 follows inequality). Put t=h+j, M=t, N=2h-j+2>=t, L=M+N-2=3h, d=3j,H=L+d=3t, E=L-t=2t-3j=2h-j. Number of extra col labels beyond t owner columns
   q=N-t=h-2j+2=E-(t-2)>=0.
For actual nonzero independent core row/col parameters alpha_i (i=1..t), beta_j (j=1..N), define literal owner-incident product polynomial
   F_i(X)=prod_{l=1..N,l!=i}(X-alpha_i beta_l)
          prod_{k=1..t,k!=i}(X-alpha_k beta_i)
of degree L. Need genuine nonempty parameter open of actual Gale columns a_i∈C^j and product params on which square coefficient map
   ⊕_i C[X]_<d -> C^j⊗C[X]_<H,   (L_i) -> sum_i a_i⊗F_i L_i
is iso (dimensions td=jH). No assumed generic independent scalar subspace arrangement.

## 2. Actual first-order deformation with free parameters retained

Choose alpha_i=lambda_i all t-th roots of unity, a_i=(lambda_i^r)_{r=0..j-1}, full row rank. For owner cols set beta_i=1+s lambda_i^j, but for q actual extra cols use freely chosen complex constants b_1,...,b_q (nonzero, distinct, not1 will suffice). Define
   Q(X)=X^t-1,
   Ψ(X)=(X-1)^(t-2) prod_{f=1}^q (X-b_f)
of degree E=t-2+q.
At s=0,
   F_i(0,X) = Q(X) lambda_i^E Ψ(X/lambda_i).
Indeed owner row factors t-1 copies (X-lambda_i), free cols ∏(X-lambda_i b_f), and owner col factors Q/(X-lambda_i), cancelling one own factor. This is the literal product incident formula, not independently chosen F_i.

Assume determinant identically zero over C(s) for these actual choices b_f, to be fixed below. Choose nonzero rational kernel L_i(s,X) deg<d, normalize by common scalar s power so all coeff formal series at0, at least one nonzero at0. Put L_i^0=L_i(0,X). Define
   P_r(X)=sum_i lambda_i^(r+E) Ψ(X/lambda_i) L_i^0(X).
At s=0 divide Q, obtain P_r=0 for r=0,...,j-1.

Evaluate original kernel identity at X=lambda_k and take coefficient of first order s. For i!=k, col factor X-alpha_k beta_i has root lambda_k at s0 and derivative -lambda_k lambda_i^j. Product of remaining factors at that X equals
   Q'(lambda_k) lambda_i^E Ψ(lambda_k/lambda_i)
because F_i(0,X)=Q(X) lambda_i^E Ψ(X/lambda_i) and divide by simple Q-factor X-lambda_k. All derivatives of other factors multiply zero at s0. This formula holds also if other free factors happen zero there; then product zero. For i=k all t-1 owner row factors vanish at X=lambda_k,s0 (t-1>=2), so derivative zero. All F_i(0,lambda_k)=0, thus derivatives of L_i do not contribute. Divide by nonzero -lambda_k Q'(lambda_k); adding k term harmless because Ψ(1)=0 (t-2>=1). Exact consequence:
   P_{r+j}(lambda_k)=0 for every k and r=0,...,j-1,
equivalently Q divides P_r for r=j,...,2j-1.
Unlike earlier odd-total proof with every free beta=1, here Ψ has variable independent extra roots. No sign assumption on parity t.

## 3. Exact Fourier/moment blocks (no folded sign ambiguity)

Write Ψ(X)=sum_m ψ_m X^m, L_i^0=sum_{l=0}^{d-1} c_{i,l} X^l. For each l transform c_{i,l} into t invertible Vandermonde moments m_{l,p}=sum_i lambda_i^p c_{i,l}, p∈Z/tZ. Coefficient of X^k in P_r equals
   sum_l ψ_(k-l) m_{l,(r+E-k+l) mod t}
where out-of-range ψ=0. Group by b=r+E-k modt. In this block set z_l=m_{l,(b+l) modt}, Z(X)=sum z_l X^l, p_k=coeff_X^k Ψ(X)Z(X). Then exact coefficient of P_r is p_k whenever that block residue fixed. Degree ΨZ<=E+d-1=2t-1. Thus zero polys for r0..j-1 impose
   p_a=p_(a+t)=0 for a in I={E-b,...,E+j-1-b} modt,
and divisibility Q=X^t-1 for r=j..2j-1 imposes
   p_a+p_(a+t)=0 for a in B={E+j-b,...,E+2j-1-b} modt.
There is NO extraneous parity sign: coefficients of Ψ already include their actual signs, no alternating transform. Both I,B size j disjoint (2j<t), with C=complement size c=t-2j=h-j. All wrap cases allowed.

For any block b define V_b as linear space of polynomials P(X)=sum_{k=0}^{2t-1} p_k X^k subject to those elementary coefficient constraints (without assuming yet divisible Ψ). It has dimension 2c+j=E: two free copies for C, one free for each B pair opposite, none in I. The actual polynomial Ψ(X)Z(X) belongs V_b. It also vanishes to order at least t-2 at X=1.

## 4. Independent initial moments and simultaneous common free roots

We show first t-2 derivative conditions at X=1 are independent on V_b for EVERY b. Their dual linear dependence would correspond to a nonzero polynomial f(k) of degree<t-2 (linear combination of falling factorials (k)_r,r=0,...,t-3, basis), annihilating all coefficient space V_b. In particular each C copy coordinate is individually free, hence f(a)=f(a+t)=0 for every a∈C, giving 2c distinct roots. By hypothesis h>=3j-2,
   2c=2(h-j) >= h+j-2 = t-2.
A polynomial of degree<t-2 cannot have that many distinct roots unless zero, contradiction. Therefore all t-2 rows independent (here E>=t-2 as q>=0), and the subspace
   K_b={P∈V_b: ord_(X=1) P>=t-2}
has exact dimension E-(t-2)=q.

Crucial use of actual free beta labels: choose the q scalars b_f successively, shared across EVERY Fourier residue b. At each selection stage each current subspace K_b of admissible coefficient polynomials (also vanishing at previously selected b_f) has dimension q-f+1>0. For each of finitely many b residues, take one nonzero polynomial in this subspace. It has finitely many zeros in C. Choose b_f outside the union of these finite zero sets, also nonzero, not1, not equal to previous choices. Then evaluation P→P(b_f) is nonzero linear functional on each current K_b simultaneously; each dimension drops EXACTLY one. No randomness, no finite tensor witness; only elementary existence of generic complex roots, and they are the SAME true extra column parameters entering every F_i. Repeat q times. If q=0, no step needed and K_b already zero. At the end, each V_b polynomial vanishing at1 to order t-2 and at every selected b_f is zero. In particular actual ΨZ belongs this space, hence zero; nonzero Ψ implies Z=0. Every source moment zero in every block, Vandermonde invertible => L_i^0 all zero, contradiction. This proves actual coefficient determinant nonzero over C(s) for a common tuple of free actual beta parameters. 
This is genuine all-parity mixed proof, not reliance on positivity of an I−RT Wronskian, and not a separate independent choice per residue.

## 5. Actual rank and consumers

The determinant polynomial in fully unrestricted alpha,beta,a is nonzero by above actual specialization. Its nonempty open intersects distinct offdiag product open, all parameters nonzero, generic full-row-rank Gale and nonzero literal owner first vectors in common irreducible parameter space. Distinct products open nonempty as independent-variable product monomials differ for distinct cells. Vandermonde A row span cannot contain any coordinate vector (polynomial deg<j<t-1 cannot vanish on t-1 distinct lambdas), so literal kernel basis gives nonzero owner columns on a nonempty open. The repeated special beta used ONLY to prove coefficient determinant nonzero, not to construct scalar Lagrange kernel. 

At true distinct actual parameters, matched ordinary core centers (i,i), first vectors h×t basis of ker A, scalar K from u=P-H=t(2h-j-2)>=0 literal pure radial powers (P=MN-t=t(2h-j+1)) identified by Lagrange weights with C[X]_<H. Actual owner contractions vanish on row/col i iff in F_i C[X]_<d, and satisfy precisely j Gale relations. Their kernel is exact coefficient map just proven iso. Thus actual conormal0 at raw exact count (h d=j L). Deleting/appending radial aux proves expected generic rank at all u.

Consume exact vector nonperfect strip extension source /tmp/aop-vector-gale-product-polynomial-nonperfect-strip-extension-20270101.Ap7rO3/PROOF.md SHA 5e7b45df65c3aae54f757f43e45905f74e42547c3b4f7d1da2f9dacdf0649845 (perfect full-block source de5ea4... also available). Adds arbitrary further physical free row/col coordinates; full h blocks preserve product coefficient iso, final partial block yields both adjacent u ranks via actual jet minor. Therefore if h>=2,h>j>=1,h>=3j-2, for ANY A>=h+j,B>=2h-j+2 (or swap), local actual (h,A,B;t=h+j;u,0,0) expected all u, no further divisibility constraint. All parity t; in particular coprime odd h,j>=3, h sufficiently large, genuine even-total mixed cases now solved. If extension audit pending, base perfect marked all-u proof stands independently.

Ordinary perfect consumer if C=hAB/(h+j)-A-B+2 integer >=max(A,B) and h|C: C/h width-h slabs each t actual ordinary owners, exterior u=R-t with R=t C/h, each local raw exactly hAB. Common supported physical rank opens intersect as previous proofs; parent full at perfect R, all ranks by remove/append. Explicit infinite family A=h+j,B=(k-1)h-j+2,C=h[(k-1)h-j+2-k], k>=3, sorted where C>=B (for h>=3 under gate automatic; h2,j1 retain check). Reduced density (h+j)/h denominator h/gcd(h,j), unbounded, including even-total coprime odd encodings. No external novelty claim. 
Scope h>=3j-2 and h>j ONLY here; smaller h>j, arbitrary owner much larger, other shapes, all ordinary nonperfect roots and AOP general remain outside. A separate general k0 extension will be independently proved rather than inferred. No Lean. No finite computation.
Independent audit requested of literal first derivative Ψ, signs/dimensions of block constraints, C-copy moment independence, common free beta root evaluations, and actual physical consumer.
