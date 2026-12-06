# Uniform polynomial path bounds for binary odd quotients (2026-12-06 JST)

M: elementary mathematical proof; C: exact finite regressions; O: original H2 remains open. Starting ledger 6c36636b8dad323d0341739be07537379be71e55. Prior path-cofactor-quotients proof d50a4b747536bba471ed2a50f2b6ee1443ec481f and common-ancestor-rigidity 67b6b265cd2f009e0008092d0e408fba25aa00b5, odd-quotient-parity-cut, unsigned-packet-cover, PATH_PLATEAUS and recent overlap/S-unit ledger entries reviewed. Exact saved H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 was fetched directly from open-math-research. The results below concern its necessary exact E and a broader local prime-tree model. No changes to the formal target. Targeted continuity, not archival-wide reproof or literature-priority claim. Subbarao-Warren (1966), DOI 10.4153/CMB-1966-018-4; Graham (1989), Fibonacci Quarterly 27, 317-322; Maciejewski arXiv:2605.20475 (2026), abstract consulted. The latter gives bounded-box reductions and thinness, not finiteness. Public https://www.erdosproblems.com/1052 and Formal Conjectures still list open.

## 1. Exact hypotheses

Let m>=1, q>=3 odd, n=mq, d=n-m, Bm=2^m+1, Q=(2^n+1)/Bm. Choose ANY ordinary prime p0 outside {2,5} dividing Q and a complete root-to-leaf path of ordinary prime labels p0,...,p_(r-1), with p_r=1. For each row p_i+1=M_i p_(i+1), M_i=2^h_i 5^w_i J_i, h_i=v2(p_i+1)>=1, w_i=v5(p_i+1), J_i an odd product of other children (1 at a leaf). The path must be genuine; no assumed cap on number of children, depth, multipliers, or exponent. Set C=Q/p0, A_i=prod_(k<i)M_k, H_i=sum_(k<i)h_k, B_i=sum_(k<i)A_k, D_i=C A_i/2^H_i. Then p0=A_i p_i-B_i, 0<=B_i<A_i, and D_i is odd, nondecreasing, with each strict increase by a factor >=3. Let D=D_r, H=H_r. Exact path cancellation is D 2^H=Q F(P), F(P)=prod_path (1+1/p). Always 0<D and D is odd.

## 2. Pure case D=1, full classification

Then C=1, every M_i=2^h_i, and Q=2^H-sum_(i<r)2^H_i. The leaf has h>=2, so sum_(i<r)2^H_i<2^(H-1). Since 2^(d-1)<Q<2^d, H=d. The binary expansion of 2^d-Q is (2^m-1)sum_(k=0)^((q-3)/2)2^(2km), hence the prefix charges are exactly 2km+j, 0<=j<m. This forces all Q_j=(2^(jm)+1)/Bm, j=3,5,...,q, to occur as actual labels; the bottom m labels in ascending order are p_j=1+2^(j+1)(2^m-1), j=0,...,m-1. If q>=9, Q_9 is composite by Q_3|(Q_9), both proper factors >1. Thus q<=7. Odd m>=3 gives a composite leaf 2^(m+1)-1. If 5|m, Q_3=(2^m)^2-2^m+1 has proper divisor (2^(m/5))^2-2^(m/5)+1 by the cyclotomic identity for fifth powers. For m>=10 with 5 not dividing m, 2^m-1 nonzero mod11 and ord_11(2)=10 imply a multiple of 11 among the first ten ascending labels, all >11. The remaining even m=4,6,8 respectively contain 121,253,511. For m=2, q>=5 forces Q_5=205. The exact surviving local cases are (m,q)=(1,3),(1,5),(1,7),(2,3), paths (3),(11,3),(43,11,3),(13,7). In a genuine odd-divisor subsource of an exact E (n|a and a/n odd), all three m=1 cases duplicate supply of 3 from the denominator subsource 2^m+1=3 (source or successor); only (2,3) can remain. This is a classification of local pure paths, not of solutions. In every D=1 case n<=7.

## 3. Inherited low-interval m bound with its exact reasoning

For row i and 0<=j<h_i, let y=p_i for j=0, and y=(p_i+1)/2^j otherwise. It is an odd prime for j=0 and even for j>0. At v=d-H_i-j, if 1<=v<=m then 2^v-1<Q/2^(H_i+j)<2^v. The affine identity D_i y=Q/2^(H_i+j)+u has 0<=u<D_i, using B_i<A_i and the extra D_i in the skipped rows divided by 2^j. Integrality implies y=ceil(2^v/D_i). Since Q>2^d/2 and D 2^H=Q F(P), all integers 2ell+2<v<=m are consumed, ell=bitlength(D). For D>1, no consumed positive v<=m has D_i=1: a row start would be even, and a skipped y=2^v would imply a pure terminal leaf p_i+1=2^(v+j), forcing D=1.

For an odd D0>1 write k=ceil(log2 D0), delta=2D0-2^k, choose least j>=1 with 2^j delta>D0; j<=k-1. Set s=k+j, R=2^(j+1)-1. Then ceil(2^s/D0)=R, 3<=R<2D0. At v congruent to s mod ord_(D0 R)(2) with 2^v>D0 R, the ceiling is an odd multiple of R greater than R, hence composite. This is the earlier short-period trap. Period <2D0^2. Distinct D_i plateaus grow by factors >=3, so sum D_i^2 <= (9/8)D^2. Thus m<=3D^2+2ell+2<=4D^2 for odd D>=3, as in the preceding proof. The m bound is inherited; the next section removes the unresolved numerator plateau with D_i=1.

## 4. New uniform numerator bound

Use 2^n+1=Bm Q. The affine formula for this full numerator has cofactor E_i=Bm D_i. All consumed numerator indices v'=n-H_i-j>=1 satisfy y=ceil(2^v'/E_i), since E_i>1 is odd, and the correction to 2^v' is positive <=E_i. All indices v'>T=max(3m,m+6ell+6) up to n are consumed (2^(n-H)<Bm D); each plateau has the following forbidden progression of odd composite ceilings.

(i) D_i=1: use v'=3m mod6m. For v'>3m in this progression, v'/m is odd divisible by 3 and >=9. The ceiling is exactly (2^v'+1)/Bm, a proper multiple of Q_3, and odd. Period 6m. This applies even if C=1, without D_i=1 being a terminal state. It is the new missing case.

(ii) D_i=D0>1 and m>=s for the trap s,R of section 3: ceil(2^(m+s)/(Bm D0))=R, since the subtraction from 2^s/D0 is <1/D0. Put K=D0 R, g=gcd(Bm,K). Then P=2m ord_K(2) g is a period modulo Bm K: 2^(2m ord_K(2)) is 1 modulo lcm(Bm,K); raising to g yields 1 modulo Bm K by the binomial theorem. Thus the ceiling at v'=m+s mod P is an odd multiple of R, greater than R in the stated high interval. P<=2m K^2<8m D0^4.

(iii) D_i=D0>1 and m<s: Bm<=2^s<2D0^2, so E=Bm D0<2D0^3. Apply the ordinary trap of section 3 directly to E; its period is <2E^2<8D0^6. Again v'>T ensures the ceiling exceeds the trap integer. These last two traps are inherited from the C>1 proof, with separate degree budgets rather than replacing m by a factor in both cases.

A constant-cofactor block cannot contain a forbidden progression over a full period. Sum over the distinct increasing D_i, using sum D_i^j<=D^j/(1-3^(-j)), j=4,6. For D>=3,
  n <= T+6m + (8m*81/80)D^4 + (8*729/728)D^6
    <= 9m+6ell+6 + (8m*81/80)D^4 + (8*729/728)D^6
    < 50D^6.
Indeed m<=4D^2, ell<=D, 9m+6ell+6<=39D^2<D^6, the next terms are <33D^6 and <9D^6. The same conclusion if n<=T is immediate. Combining with section 2 gives the **uniform n<=50D^6 for EVERY genuine binary odd quotient path**, including C=1 and D=1. No saturation condition. This replaces the previous 50D^8 for C>1 and 2^(16D^2) for C=1,D>1. There is no dependence on q separately.

## 5. Consequences in the exact E

Let N=2^a 5^e prod_P p, where P contains distinct primes other than 2,5, and (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p. Ordinary supply is unique, yielding disjoint complete ordinary forests. Write a=b u, b=2^v2(a), u odd, X=v5(2^a+1)+sum_D2 v5(p+1). For ANY finite collection of odd quotient factors Q_i whose product divides 2^a+1, take their complete ordinary forests S_i. All ordinary labels in different S_i are disjoint. Define H_i=sum_Si v2(p+1), W_i=v5(Q_i)+sum_Si v5(p+1), R_i=H_i-max_P sum_path v2(p+1), where P ranges over root-to-leaf paths; if S_i empty use R_i=0. The exact terminal cofactor identity for a path, D=c_Q R_O 5^W_path=2^H_O 5^W_i/F(O), O=S_i minus P, yields D<=2^R_i 5^W_i on a maximizing path. Consequently
  log2 max(1,n_i/50) <= 6R_i+6(log2 5) W_i.
If S_i empty, Q_i=5^W_i, and 2^(2n_i/3-1)<Q_i gives the same loose inequality. Sum and use sum W_i<=X:
  **sum_i max(0,log2(n_i/50)) <= 6 sum_i R_i + 6(log2 5)X.**
In particular use disjoint prime-power cyclotomic layers Q_(q,j)=(2^(b q^j)+1)/(2^(b q^(j-1))+1)=Phi_(2bq^j)(2) for every odd q^k||u and j=1,...,k. If R=sum R_(q,j),
  Omega(u) log2(b/50) + (1/2)sum_(q^k||u) k(k+1) log2 q <=6R+6(log2 5)X.
The positive-part inequality is stronger at small n. This forces an aggregate residual cost on all disjoint layers, with no bound on X, multiplicities, number of roots, or depth, and handles unit initial cofactors. It is a lower bound on required residual, not an absolute upper bound on a.

Use the previous common-ancestor bound: two incomparable marks at level L in an odd quotient give K-H_common<23L+34, K>=d-L (K=total logarithmic smooth mass base 2). Extend the common ancestor chain through one mark to a leaf. Then c_Q<2^(L+1) and D<2^(24L+35) as in the previous path bridge. Hence n<2^(144L+216) for ANY incomparable pair, eliminating the prior extra C>1 premise. No claim that such marks occur, or that a growing level covers the forest. The remaining general non-saturated regions and unbounded X escape are open.

## 6. Verification and scope

Python/SymPy 1.14.0, audit.py executed twice byte-identically, verification.json. Exact integer/Fraction checks: 1600 pure word checks (4 admitted,1596 proper-divisor witnesses),800 D_i=1 traps,1800 nonunit plateau profiles (1254 large m,546 small m),5400 modular composite traps,10000 constant checks,56 quotient inputs through n=42,102 local paths including repeated known controls,249 rows,468 numerator and12 lower quotient ceiling checks,6 local pure path occurrences,3 nonpure C=1 paths,3 known exact E controls outside H2 and3 actual disjoint layer checks. No local path had a nonempty high interval at the conservative cutoff T; modular traps were tested separately without expanding the enormous exponents. Finite regressions do not prove the universal statements; local paths are not H2 solutions. No new Lean kernel acceptance; Lean/Lake absent locally. No official checker/submission, role/lease or old-repository operations. No numerical completion percentage increase and no unconditional global a,e,X cap. Next: derive a contradiction from the required total residual across actual source layers rather than assume a residual upper bound.
