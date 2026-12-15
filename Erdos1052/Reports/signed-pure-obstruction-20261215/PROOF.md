# All-size exclusion of pure non-five signed factors and double-charge layers
2026-12-15 JST. Paper-level deductions for the exact single-five unitary-perfect balance. This is NOT an unrestricted absolute bound, Lean proof, or official node closure. A complete forest is called pure if every row has zero five charge. We prove an all-size classification of the pure N(k) factors and double-charge obstructions for full signed packet pairs. The signed transport, smooth-source telescoping and path estimates are inherited; the single-leaf argument with modulus 11 and the two-sided small-ratio test are the new deductions.

## 1. Setting

Let n=2^a 5^e prod_P p, with distinct ordinary odd primes p other than 5, be unitary perfect. Unique ordinary prime supply in
(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p
makes the ordinary descendants of any disjoint divisor factors of the binary numerator disjoint complete forests. At each ordinary vertex p, write p+1=2^h 5^w J, h>=1, w>=0, J the product of ordinary children. For a complete forest with root product R and abundance F=prod_p(1+1/p), telescoping gives R F=2^H 5^W, H=sum h and W=sum w; F<2. A pure forest has W=0. In this report, the signed factors being discussed are 5-free and >1 unless explicitly stated otherwise.

Assume a=2u, u odd. For odd k|u define chi(k)=1 if k=1,7 mod8 and -1 otherwise, N(k)=2^k-chi(k)*2^((k+1)/2)+1, T(k)=2^k+chi(k)*2^((k+1)/2)+1. N(k)T(k)=4^k+1, the two factors are coprime, and N(k) is 5-free. These identities and the signed transport N(k)|N(kr), T(k)|T(kr) for odd r were proved in signed-leaf-budget-20261212 and signed-low-charge-20261215. They also follow by reducing 2^(kr) and 2^((kr+1)/2) modulo the signed factor using U^2=-1, sV=-(U+1), U=2^k,V=2^((k+1)/2). We use their resulting coprime integer factors N_d=prod_{k|d}N(k)^mu(d/k), T_d similarly, of Phi_(2d)(4). Integrality follows by ordinary prime valuation: the signed factors at d have disjoint prime supports, and all lower factors divide the corresponding signed factor at d. The sum of the two signed valuations is the nonnegative cyclotomic valuation. LTE gives v5(T(k))=1+v5(k) and v5(N(k))=0. Thus for d>1, T_d is 5-free unless d is a positive power of 5, when its valuation is one.

## 2. Uniform cap for pure ordinary forests, with or without 3 and 7

We give details because the cap with both 3 and 7 allowed is needed. Choose the smallest child of every nonleaf to partition the forest into ascending paths. Every path starts at a distinct Mersenne prime 2^h-1 (h prime). For q->r along an ascending path, r>=2q-1. The entire path starting at q contributes at most U(q)=(q+1)/(q-1), by telescoping the comparison sequence 1+2^i(q-1). Write f(q)=(q+1)/q.

If 3 occurs, its only possible ordinary supplier is the only ordinary label 2 mod3, and its path follows 3 because the smallest child is selected. All labels on other paths are 1 mod3. For two consecutive labels q,r both 1 mod3 the effective multiplier (r+1)/q is even and 2 mod3; it is either 2 or >=8.

The path from 3: the first parent is 11 or >=23 (5 forbidden, 17 has repeated ordinary factor 3). If it is 11, the next multiplier is even and 1 mod3, so the next parent is 43 or >=109. After 43 the next minimal candidate 85 is composite, and thus a parent is >=343. The resulting uniform bound, including shorter paths and all larger alternatives, is E3=f(3)f(11)f(43)U(343)=256/171. If 3 has no parent, just f(3) is used, which is smaller.

For the path from 7 the next parent is 13 or >=55; from 13 it is 103 or >=181 (25 is composite); from 103 it is >=823 (205 is composite). The bound is E7=f(7)f(13)f(103)U(823)=512/411. For 31 the next parent is 61 or >=247, and from 61 it is >=487 (121 composite). Thus E31=f(31)f(61)U(487)=256/243. For 127, the first candidate 253 is composite, so E127=f(127)U(1015)=512/507. At every alternative above use U for the remaining path; the comparisons to E3,E7,E31,E127 are exact rational inequalities verified in check.py. These bounds remain valid if a path contains branching rows, because effective multipliers include the other child product. The supplier of 3 cannot occur along the other paths by the path selection.

All remaining Mersenne leaf exponents are odd >=13 (2^11-1=23*89). Their product of U bounds is <=1/(1-sum_{odd h>=13}2^(1-h))=3072/3071. Therefore, with C=E3 E7 E31 E127*(3072/3071),

    F <= C = 17592186044416/8863611798717 < 199/100 < 2.
    F <= C/E3 < 4/3 if 3 absent.
    F <= C/E7 < 8/5 if 7 absent.
    F <= C/(E3 E7) < 12/11 if 3 and 7 absent.

These are genuine arbitrary-size bounds, with no cutoff on labels, heights, number of leaves, or number of vertices.

## 3. Classification of pure N(k) for ALL odd k

Claim: if N(k) is the root product of an ordinary complete pure forest in the exact setting, then k is 1,3,5. Conversely those three integers have pure forests in the ordinary factor model, without asserting that they extend to an actual H2 solution.

Case chi(k)=-1. For k>=17 let m=(k-1)/2, x=2^-m. N(k)=2^k(1+x+x^2/2) lies strictly between 2^k and 2^(k+1). Since F=2^H/N(k) is between 1 and 2, necessarily H=k+1. But F=2/(1+x+x^2/2)>199/100 when x<=1/256. This contradicts Section 2. For the remaining k=3,5,11,13: N(3)=13 and N(5)=41 have pure complete closures respectively {13,7} and {41,3,7}. N(11)=2113 is prime, with forced path 2113->151->19; the row 19+1=20 supplies 5, contradicting purity. N(13)=8321 has prime factor 53 and 53+1=54 has repeated ordinary factor 3, impossible even without purity.

Case chi(k)=1, k>1. Again m=(k-1)/2, x=2^-m; N(k)=2^k(1-x+x^2/2), so H=k=2m+1. Then F=1/(1-x+x^2/2)<1/(1-x). Every leaf is 2^h-1 with h>=m+1, since otherwise its own abundance >=1/(1-x). Two leaves would already spend >=2m+2 dyadic units, exceeding H. The forest has exactly one leaf and is therefore a single unary tree. Its root N(k) must be prime. Write

    P_i=1+2^i(2^m-1), i=1,...,m+1.

The root is P_(m+1); all P_i for i>=2 have v2(P_i+1)=1, and their forced ordinary child is P_(i-1). Thus every P_i must be prime; P_1=2^(m+1)-1 is the leaf. For odd m>=3, this is composite since m+1 is even >2. For even m>=10, the powers 2^i, i=1,...,10, run through all nonzero residues mod11. If 2^m-1 is nonzero modulo11, one P_i with 1<=i<=10 is divisible by 11 and >11, impossible. Hence 2^m=1 mod11, so 10|m, and in particular 5|m. Put z=2^(m/5). But P_m=z^10-z^5+1 has proper divisor z^2-z+1: modulo that polynomial divisor z^3=-1,z^6=1,z^5=1-z,z^10=-z. This contradicts primality. The remaining even m with chi(k)=1 are 4 and 8 (m=0 gives k=1, N=1). For m=4 P_3=121; for m=8 P_1=511=7*73. Both composite. This completes the classification, for arbitrary k, not just k prime.

In particular every prime divisor q>=7 of u forces an ordinary positive-charge row within N(q)=N_q. These are independent of all T_q and all other cyclotomic packets by unique supply.

## 4. Prime-index double-charge allocation

If q>=17 is prime, T_q=T(q)/5 is an ordinary factor. For m=(q-1)/2 and x=2^-m<=1/256, T_q=2^q(1+chi(q)x+x^2/2)/5 lies strictly between 2^(q-3) and 2^(q-2). If its forest is pure then H=q-2, and

    6/5 < F=(5/4)/(1+chi(q)x+x^2/2) < 13/10 < 4/3.

Thus 3 is absent; purity with 7 absent would contradict the no3/no7 cap. Hence a pure T_q must contain leaf 7. At most one such prime-index T_q can be pure. If e=2 mod4 then 13 is a five-source root with child 7, so every T_q is positively charged. Together with Section 3, this gives two disjoint charged forests per such q (with at most one exception across all q in the general case). This does not merely force positive own charge at a root: the guaranteed charge can occur anywhere in its complete descendant forest.

## 5. Double-charge obstruction in nonsquarefree signed packets

Let d|u,d>1, R=rad(d), c=d/R. Assume c=3 mod4 and c>=19. Both signed factors N_d,T_d are 5-free (d cannot be a power of 5). Set r=(c-1)/2, x=2^-r<=1/512, and E=phi(d). The normalized factors B_N=N_d/2^E,B_T=T_d/2^E are products over j|R of f_s(y_j)^mu(R/j), where f_+(y)=1+y+y^2/2, f_-(y)=1-y+y^2/2, y_j=2^(-(cj-1)/2)=x^j/2^((j-1)/2); the signs for N,T are opposite at each j. The leading j=1 factor is f_+(x) or f_-(x), both with exponent mu(R). All other factors and their inverses lie in [1-y_j,1/(1-y_j)]. Thus their product and inverse lie in [1-S,1/(1-S)], where

    S=sum_{odd j>=3} y_j=x^3/(2(1-x^2/2))<x^3.

One of B_N,B_T is >1 and the other <1. More precisely the two quantities L (the larger normalized factor and the reciprocal of the smaller normalized factor, in either order) each have one of the forms f_+(x)*P or P/f_-(x), with 1-S<=P<=1/(1-S). For 0<x<=1/8 they obey

    1/(1-2x/3) < L < 1/(1-x).                         (*)

Here are elementary interval calculations. For the upper inequalities:
(1-x)f_+(x)=1-x^2/2-x^3/2 < 1-S,
and f_-(x)(1-S)>1-x+x^2/2-S>1-x.
For the lower bounds, (1-x*2/3) f_+(x)(1-S) >= (1-2x/3)(1+x-2x^3)>1, since x/3-2x^2/3-2x^3>0. Also (1-2x/3)(1-S)-f_-(x) > x/3-x^2/2-x^3>0. These establish (*) and the directions of both normalized factors, without factorization or count restrictions.

For the smaller normalized factor, if it were pure its abundance would be L: since 1/L is between 1/2 and 1, H=E. Every Mersenne leaf exponent h must exceed r because F<1/(1-x). Since r is odd >=9, h must be odd >=r+2. Using all such exponents in the ascending-path estimate gives

    F <= prod_{odd h>=r+2} (1-2^(1-h))^-1
      <= 1/(1-2x/3),

contrary to (*). For the larger normalized factor, purity implies H=E+1, F=2/L>2(1-x)>=511/256>199/100, again impossible. Hence BOTH signed factors have positive charge, independently, for every d with c=d/rad(d)=3 mod4 and c>=19, regardless of the size or number of exponent primes.

Variant: for c=3 mod4 and c>=7, x<=1/8, the smaller normalized factor is always charged by the same leaf argument (r>=3); the larger normalized factor if pure satisfies F>2(1-x)>=7/4>8/5, so must contain 7. Thus for all these layers together there is at most one unpaid larger normalized factor, and no exception when 7 is in the five-source tree.

In particular if q>=19 is prime with q=3 mod4 and q^j|u for even j>=2, then c=q^(j-1)=3 mod4 and both signed prime-power layers must have positive charge. More generally the conclusion does not require a prime-power index: mixed d are covered. The all-size statement excludes the entire subfamily of these packet geometries in which either signed factor is pure.

## 6. Even-r extension: two explicit compulsory primes

The interval proof (*) did not use the parity of r. Let c=d/rad(d)>=19 be any odd integer and again r=(c-1)/2, x=2^-r. If d is not a power of 5, the larger normalized signed factor always has positive charge by the same 2(1-x)>199/100 cap. For the smaller normalized factor, purity still requires F=L with (*) and every Mersenne leaf exponent >r. In addition, in BOTH possible forms of L we have L>=1+x-2x^3: f_+(x)>=1+x, 1/f_-(x)>1+x (because (1+x)f_-(x)<1), and 1-S>1-x^3.

Suppose r is even. If the leaf p_0=2^(r+1)-1 is absent, all leaf exponents are odd >=r+3 and F<=1/(1-x/3), contradicting (*). Thus p_0 is prime and present. No 3 can occur because every label exceeds 2^r-1; every label is therefore 1 mod3. If the first parent of p_0 on the selected ascending path is not 2p_0-1, it is absent or >=8p_0-1. In that case the path contribution is <=f(p_0)U(8p_0-1)=1/(1-5x/8). All other leaves have exponents odd >=r+3 and combined path contribution <=1/(1-x/3). Hence

    F <= 1/[(1-5x/8)(1-x/3)] < 1+x-2x^3 <= L.

For the strict middle inequality, the positive denominator is >=1-23x/24. Multiplying by 1+x-2x^3 yields a value >=1+x/24-23x^2/24-2x^3>1 for 0<x<=1/512. Contradiction. Consequently the smaller normalized factor, if pure, must contain both of the primes

    2^((c+1)/2)-1,   2^((c+3)/2)-3,

with the second supplying the first. Thus for every odd c>=19, if EITHER of these numbers is composite, both signed factors must have positive total charge (counting direct smooth charge). In particular this recovers the c=3 mod4 result. For d a power of 5, T_d already includes direct factor 5, and the identical pure-factor argument applies to N_d regardless of whether it is the larger or smaller normalized factor. This gives an explicit all-size obstruction without the parity restriction c=3 mod4, though the two primality conditions are not ruled out for every c.

## 7. Scope and source links

This establishes a stronger local charge allocation in the binary t=1 stratum, not a uniform upper bound on X, e, or a. In particular X includes the direct v5(2^a+1) and the ordinary binary sum of w; it need not be small. The two charged factors are disjoint for each relevant packet and across distinct d, so charge lower bounds can be added, with overlaps in the classes of d counted only once. No inference is made about a when t=0 or t>=2. No proof that the remaining charged configurations cannot occur. No new UPN, Lean kernel checking, official submission, or complete historical priority audit.

Sources:
- Official H2 (live retrieved, open): https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Exact archived target: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/h2-further-proof-20261207/TARGET_H2.txt
- Inherited signed transport, separate no3/no7 caps, and whole-packet charge: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/signed-leaf-budget-20261212/PROOF.md
- Prior pure unsigned quotient classification: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/pure-quotient-closure-20261209/PROOF.md
- Prior signed root-charge (not whole signed-subtree purity) result: user-provided signed-low-charge PROOF.md attachment, read in this turn. The attempted remote path lookup returned 404; the attachment is the source actually consulted.
- Original problem: https://www.erdosproblems.com/1052 (live page retrieval unavailable this turn).

Verification: Python check.py is an exact integer/Fraction regression of all cap comparisons, small exception labels, the modulus-11 and cyclotomic obstruction, signed factor arithmetic and two-sided estimates. The general deductions above are mathematical proofs, not inferred from a bounded index enumeration.
