# Cross-source root congruence descent and synchronized-tail finiteness
2026-12-15 JST. All-size paper-level necessary conditions for the actual odd-a assigned H2. Effective conditional bounds on a,e,X without any bound on unary word length, period, or multiplier sizes. A separate Thue-Mahler reduction closes synchronized pure several-ray tails at fixed X. Not an unconditional absolute bound, not Lean checked or officially submitted.

## 1. Setup and root-product congruence (arbitrary forest)
As in odd-transfer-coloring, write n=2^a 5^e prod p with a odd, e=4 mod 8, ordinary primes distinct outside 2,5. The two source root products are exactly 2^a+1 and (5^e+1)/2. Root 3 is binary, root 313 five. All other ordinary primes are 1 mod 3. The total ordinary row heights and five charges are a and e, respectively (by v2,v5 of the UPN identity, noting 5 does not divide 2^a+1 when a is odd). The binary five-charge X and five height Y satisfy e>=X, a>=Y, 2^Y<5^X<2^(Y+1).

Select b>=1 binary roots and c>=1 five roots, excluding 3 and 313. Let D_B,D_F be products of the unselected binary and five roots, so in particular 3|D_B, 3 does not divide D_F, both odd and 5-free. Suppose all selected roots are congruent to a common residue z modulo M=2^h 5^w, with h,w>=0. No restriction on their subtrees.
Then
  2^a+1 = D_B z^b (mod M),
  5^e+1 = 2 D_F z^c (mod M).
Eliminating z (no divisions in the congruence), gives
  (2D_F)^b (2^a+1)^c == D_B^c (5^e+1)^b (mod M).       (1)
Define
  P(T)=D_B^c(T+1)^b-(2D_F)^b,
  Q(T)=(2D_F)^b(T+1)^c-D_B^c.
Reducing (1) modulo 2^min(h,a) and 5^min(w,e) yields
  min(h,a)<=v2(P(5^e)), min(w,e)<=v5(Q(2^a)).            (2)
Neither evaluated polynomial is zero: P(5^e) is nonzero modulo 3, since 3|D_B and 3 does not divide 2D_F; Q(2^a) is odd. These simple nonvanishing tests are the reason to retain the protected binary root 3. Both polynomials have nonzero constant coefficient by parity. Their leading coefficients are units at the relevant prime (D_B at 2, 2D_F at 5).

## 2. Explicit logarithmic valuation bound
Set L=max(b,c), T=3+b bitlength(2D_F)+c bitlength(D_B), and
  K=1200 L^2 (35L)^6 5^L T.                             (3)
Here bitlength(t)=floor(log_2 t)+1 for positive integer t.
For P, each algebraic root alpha satisfies
 (alpha+1)^b=(2D_F)^b/D_B^c.
Its degree d<=b, and standard absolute logarithmic height inequalities give
 h_alg(alpha)<=ln 2+max(b ln(2D_F),c ln D_B)/b < T.
Each alpha is nonzero. At a prime above 2, since v2(alpha+1)=1, alpha is a 2-adic unit. In particular
  v2(5^e-alpha)=v2(5^e alpha^(-1)-1).
For Q every root beta satisfies
 (beta+1)^c=D_B^c/(2D_F)^b;
 d<=c, h_alg(beta)<T and beta!=0. Since beta+1 is a 5-adic unit, v5(beta)>=0; roots with v5(beta)>0 have v5(2^a-beta)=0. For unit roots use v5(2^a beta^(-1)-1).
Apply Yu's p-adic logarithmic-form bound in the formulation of Lemma 3.1 of the 2023 Results in Mathematics paper cited below. For l=2, field degree d<=L, ramification index E and residue degree f at the chosen prime above p, the bound on the ideal valuation of a nonzero gamma_1^n gamma_2^(-1)-1 is
  19(20 sqrt(3) d)^6 E * p^f/(f ln p)^2
      *ln(exp(5)*2d)*H_1 H_2 ln B,
where H_i>=max(h_alg(gamma_i),ln p) and B>=max(n,3). Divide by E for the normalized valuation v_p(p)=1. Choose H_1=2, H_2=T, B=max(n,3). The bases are (5,alpha) at 2 or (2,beta) at 5. The nonzero hypothesis follows from Section 1, since an equality to a root would make the polynomial zero.
Because 20 sqrt(3)<35, 1/(f ln p)^2<4 for p=2,5, p^f<=5^L, ln(exp(5)*2d)<=7L, the bound is <=1064 L (35L)^6 5^L T ln(3n). Factor the polynomial over an algebraic closure of Q_p. For each of its at most L roots use the corresponding embedding of its own degree <=L field; the monic factor valuation sum is legitimate without forming the larger splitting field. Leading coefficient contributes zero. This proves
  v2(P(5^e)) <= K ln(3e),
  v5(Q(2^a)) <= K ln(3a).                               (4)
All constants rounded upwards; no primality or finite index cutoff is needed in this reasoning. In particular, for *any* set of selected roots, let G be the gcd of all nonzero pairwise differences. Since the two source root sets are disjoint and nonempty, G>0. Equation (4) bounds min(a,v2(G)) and min(e,v5(G)) as in (2), independent of the individual selected root sizes.

## 3. Effective synchronization bound for arbitrary mixed multiplier words
Assume the selected roots are reached by b+c unary chains, all with the same finite sequence of smooth multipliers 2^u 5^v, u>=1,v>=0, starting at distinct fixed prefix labels p_i. No restriction on repetitions, length or multipliers. More generally all their composite affine maps need only have identical slope M=2^h5^w and translations congruent modulo M; the proof also works whenever the congruence and height/charge hypotheses below hold. For identical words the final root labels have form M p_i - V with a common integer V, proving the congruence.
If the rest of the forest is fixed with total height H0 and charge W0, then exactly a=H0+(b+c)h and e=W0+(b+c)w. In fact it suffices to have h<=a,w<=e, a<=H0+(b+c)h, e<=W0+(b+c)w for fixed H0,W0>=0 (bounded unsynchronized residual height/charge). Put
  A=H0+W0+3+(b+c)K.
By (2),(4) and tension of the charges, Z=max(a,e,3) <= A(1+ln(3Z)) <=3A sqrt(Z) for Z>=3: ln Z<=sqrt Z and 1+ln 3<=2 sqrt Z. Hence
  BOX: max(a,e,X) <= 9 A^2.                             (5)
This directly caps X, not merely each fixed-X exponent, for the specified shape. It is uniform in ALL common multiplier words, not just templates having bounded period or complexity. It also applies to different chains whose selected roots satisfy (1) and the stated inequalities. For a general arbitrary root congruence with a<=H0+C h and e<=W0+C w, h<=a,w<=e, use A=H0+W0+3+C K for any fixed positive C. No general proof that the complement products, selected counts or residual budgets can be bounded by absolute constants. In particular (5) is not ever a numerical absolute bound for all H2 solutions.

There is also a quantitative obstruction even when the complement products vary. Write k_L=1200 L^2 (35L)^6 5^L, so K=k_L T. Under h<=a,w<=e and a<=H0+C h,e<=W0+C w one has Z<=H0+W0+3+C k_L T ln(3Z). Thus, whenever H0+W0+3<=Z/2,
  T>= Z/[2 C k_L ln(3Z)].
In an unbounded family with bounded L,C and residual height/charge o(Z), the combined bitlength b bitlength(2D_F)+c bitlength(D_B) must therefore grow at least on the order Z/ln Z. This excludes even varying complements whose logarithmic sizes are o(Z/ln Z), without assuming they are fixed. It does not establish that inequality on the complements for arbitrary solutions.

A useful elementary special case: when D_B ==3 mod 8 and e=4 mod8, every actual five root is 1 mod8 because the order of 5 modulo it has 2-adic valuation exactly 3. If a>=3, 2^a+1==1 mod8. If h>=2, the common residue is 1 mod4 (using a five root), hence D_B z^b==3 mod4, contradiction. Thus h<=1 in that case. With the height inequality, a<=H0+b+c; also X<(a+1) ln2/ln5 by 5^X<2^(Y+1)<=2^(a+1). The condition more generally is D_B==3 mod4. In the actual H2 setting the protected root 3 alone gives that condition if it is the only unselected binary root.

## 4. Entirely one-sided synchronized tails at fixed X, including arbitrary high periods
Suppose X is fixed, the five side is complete, and the fixed binary prefix contains 3 and consumes all binary five-charge X. The only remaining binary rows form r>=2 disjoint pure unary tails from distinct fixed p_i, each with the same composite affine map x -> M x-V where M=2^h. This may come from identical arbitrary lists of multipliers, or different lists giving the same map. Let D_B be the product of other actual binary roots, H_B the height of the fixed binary prefix (all binary rows outside these tails). Then a=Y+H_B+r h with Y fixed. Root source identity gives the exact homogeneous form equation
 F(M,V)=1,
 F(U,V)=D_B prod_i(p_i U-V)-2^(Y+H_B) U^r.              (6)
Every integer solution has gcd(M,V)=1, by homogeneity and the right side 1. GF(U,V)=U F(U,V) has at least three distinct linear factors over C. Indeed F(0,V)=D_B(-V)^r, so U is not a factor. For r=2 the polynomial F(1,V) has positive discriminant after dividing by D_B, namely (p1-p2)^2+4*2^(Y+H_B)/D_B. For r>=3 its derivative is the derivative of the product of r distinct real linear factors with distinct real roots p_i; by Rolle has r-1 distinct real roots. Thus F(1,V) cannot have only one distinct complex root. Consequently GF(M,V)=2^h is a primitive Thue-Mahler equation with prime set {2}, and a fixed form with >=3 distinct linear factors. The effective Thue-Mahler theorem (including reducible forms) yields a computable upper bound for M,V and hence h,a. This removes the earlier bounded template complexity or one-ray hypotheses in this synchronized fixed-prefix class, including r=2. No actual Thue-Mahler numerical solve performed: the effective theorem is a paper-level reduction. If the synchronized mixed tails are entirely binary with the five root product fixed, e is fixed and the shared five exponent w has only finitely many possibilities (e>=r w). The same F with p_i replaced by 5^w p_i and M replaced by 2^h works, since a=Y+H_B+r h, Y from X (also finite). If the synchronized tails are entirely five-side with fixed binary source, a fixed implies h has finitely many possibilities, e=W0+r w where W0 is total prefix charge; analogously take U=5^w and F(U,V)=2D_F prod_i(2^h p_i U-V)-5^W0 U^r; GF(U,V)=5^w. The same argument applies for r>=2. The single-ray case is not claimed by this Thue-Mahler reduction; the prior rational shadow bounds handle suitable single-ray shapes.

## 5. Scope and remaining work
This is a new root-level constraint on finite actual solutions; no need to infer a finite-leaf limit or rational product of individually irrational factors. It caps actual transfer when a substantial common congruence accounts for both exponent budgets. It also closes fixed-X synchronized pure tail shapes by an independent effective Diophantine theorem. Identical arbitrary lists can have unlimited subword/template complexity, so this does not follow from bounded-period template peeling. In general the terminal residues of distinct roots need not agree modulo high powers, most of the exponent charges may belong to unrelated trees, and D_B,D_F,b,c may vary without bound. There is no assertion that all solutions satisfy these synchronization/residual hypotheses. No unconditional X or odd a cap, Lean proof, or claim of novelty priority. The finite check only validates exact algebra and constants in synthetic controls, not Yu or Thue-Mahler theorems nor the occurrence of the prescribed forest shapes.

Sources:
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Odd-stratum identities and protected roots, preceding report https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Yu logarithmic-form bound: Lemma 3.1, Additive Diophantine Equations with Binary Recurrences, S-Units and Several Factorials, Results in Mathematics (2023), https://link.springer.com/article/10.1007/s00025-023-01871-0 (formula (3.5); normalized valuation as in (3.1)).
- N. Tzanakis and B.M.M. de Weger, Solving a Specific Thue-Mahler Equation, Mathematics of Computation 57 (1991), pp. 799-815, introduction p.799 states effective general primitive equation for forms with >=3 distinct linear factors, https://www.math.uoc.gr/~tzanakis/Papers/SpecificThueMahler.pdf
- Previous rational-shadow gap https://github.com/miracleyacchi-lab/open-math-research/tree/877c376df05339e23a3bf8ed31e3859db4428717/Erdos1052/Reports/mixed-ray-irrationality-20261215
- Previous template upper bounds https://github.com/miracleyacchi-lab/open-math-research/tree/b082df5852ab1723a23418a4e73869e3ab529af1/Erdos1052/Reports/unrestricted-template-transfer-20261215
