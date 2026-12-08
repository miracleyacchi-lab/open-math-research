# Short exponent relations and direct-child products (2026-12-09 JST)

Original H2 unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, target blob b9ea54b770ec502f2dc5884bfa3e4178546b9985. Start ledger 4543ac362055cf4f82685af224c32cc49dc0a286, workflow fb9b51954cdb05c7853fc7ecf13157b5167c76a1, verification fee1ace03945d460fdcefe86e70a28de4395f539. Relevant root-product, transfer and polynomial gcd arguments reviewed; not an archive-wide novelty or reproof claim.

For exact E, (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod(p), P distinct odd primes except 5. Every ordinary prime has exactly one supplier. Disjoint true-root forests D2,D5 are oriented from larger parent to smaller child. Write p+1=2^h 5^w J_p, J_p the ordinary child product; J_i is the product of J_p over true roots of Di, not all descendants. c=v5(2^a+1), X=c+sum_D2 w, Y=sum_D5 h. Valuations give sum h=a, sum w+c=e; telescoping F(D2)=5^X/[2^Y(1+2^-a)]>=1, so lambda Y<X<=e, lambda=log_5 2.

## 1. Elementary effective short-relation lemma

e>=41, C>=2 even, odd m>1, m divides both 5^e+1 and C*5^w-1, w>=0. b=ceil(log_5 C). Then log_5 m < (8/3)sqrt(eb). If 4b>=e, log_5 m<e<=2sqrt(eb). Otherwise q=ceil(sqrt(e/b)); partition q+1 residues iw mod e into q half-open intervals of width e/q. Two give 1<=u<=q and d=uw-ve with |d|<e/q. Mod m, C^u 5^d=(-1)^v. Clearing negative exponents gives a nonzero integer multiple of m (nonzero by parity), absolute value <5^(qb+floor(e/q)+1). The exponent is <=2sqrt(eb)+b+1 <(8/3)sqrt(eb), using b<e/4 and sqrt(eb)>6. Composite m allowed.

## 2. Even e (all exact E)

Each five-source true root has ord_p(5) with v2>=2, hence h=1. Leaf p=2*5^w-1 has positive even w, since odd w gives a multiple of 3 greater than 3. Thus 2^e=5^(-we)=1 modulo p. The distinct leaf product divides 2^e-1 (inherited). Total true-root product=(5^e+1)/2. Since lambda<4/9, nonleaf log_5 mass >e(1-lambda)-lambda >13e/24 for e>=41. Apply lemma with C=2J_p for each nonleaf: S=sum sqrt(ceil(log_5(2J_p))). Then (13/24)e < (8/3)sqrt(e)S implies sqrt(e)<(64/13)S<5S. For J>=3, ceil(log_5(2J))<=ceil(log_2 J), since 5^k>=2^(k+1) for k>=1. Also sqrt(ceil(log_2 J))<=log_2 J (split at 2, with log_2 J>1.5). Therefore **e<25(log_2 J5)^2**. No bound assumed on X, depth, root count, e or individual ordinary labels.

## 3. Binary source and combination

All binary true roots have h<=2: h>=3 gives p=7 mod8, (2/p)=1, v2(p-1)=1, thus odd ord_p(2), impossible. Even a forces h=1 by the order. Pure true-root leaf only 3; charged leaves <=X<=e; nonleaf roots <=log_2 J2. Thus r2<=e+1+log_2 J2, 2^a<5^c R2<=2^(2r2)5^e J2. Hence a<5e+2+3log_2 J2, or a<4e+1+2log_2 J2 when a even. Combining with section 2: **a<125(log_2 J5)^2+3log_2 J2+2**, improved to **a<100(log_2 J5)^2+2log_2 J2+1** if both even. Bounded J2,J5 implies finiteness for the even-e branch, and bounded J2 at fixed e for all parities; closure determined by the two sources. In particular this covers families whose pairwise noncommon labels are all true roots in their own forests: all nonroots must lie in the first support. This comparison is not forced by H2.

## 4. Odd e

For a five-source root with h>=2, w=0: otherwise p=-1 mod5, p=3 mod4, (5/p)=1 and odd order, contradiction. Let U=sum h over high-h true roots. Their log_5 mass <=lambda U+log_5 J_H, with J_H their child product. Low-h leaf product divides 2^e-1 as before; low-h nonleaf bound is <=(8/3)sqrt(e)log_2 J_low. In all parities (13/24)e<X+(8/3)sqrt(e)log_2 J5, so X<=e/4 implies e<84(log_2 J5)^2. By BCZ, low-h leaves have total log mass o(e) (gcd of 5^(2e)-1 and 2^(2e)-1). Thus odd e->infinity and log_2 J5=o(sqrt(e)) require X/e->1, lambda U/e->1, e-X=o(e), Y-U=o(e). With bounded J5, the high-h nonleaf coefficient J_p lies in a finite fixed set, and the multiplicative-group gcd theorem applied to u=J_p2^h,v=-5^e yields ln p=o(e): u,v are independent by valuations at 2,5, p=u-1 divides 5^e+1, and max height is e ln5+O(1) because p<=5^e+1. Boundedly many nonleaf roots then have total log mass o(e). High-h pure Mersenne true-root leaves must carry e ln5-o(e), each with log=o(e) by the same theorem, so their number tends to infinity. Aside from 3, their exponents are odd primes h=3 mod4 (quadratic nonresidue of 5). No exclusion of this possibility or uniform J2,J5 is proved. Both general bounded-X and unbounded-X cases and H2 remain OPEN.

## 5. General unitary perfect numbers

Fix odd prime q|n, e=v_q(n), any unitary perfect n. For odd r dividing q^e+1 let t=v_r(q^e+1)<=f_r=v_r(n), and factor r^f_r+1=C_r q^w, C_r even and q-free. Mod r^t, C_r q^w=1, q^e=-1, so r^t divides C_r^(2e)-1. Group by C: product of supplied prime powers divides gcd(q^e+1,C^(2e)-1), hence gcd(q^(2e)-1,C^(2e)-1). A fixed finite coefficient set makes total odd-part logarithm o(e) by BCZ (q odd and C even independent). The two-part of q^e+1 is bounded for fixed q. Thus e cannot diverge in this fixed-coefficient class, even with repeated other primes and split supplies. Does not prove the general finite-coefficient premise.

Sources: Bugeaud–Corvaja–Zannier, Math. Z. 243 (2003), 79–84, DOI 10.1007/s00209-002-0449-z. Corvaja, RIMS 1710 (2010), pp.1–6, Theorems 2–3, https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1710-01.pdf (text and page 2 image checked). Prior true-leaf product and fixed polynomial gcd arguments credited.

Verification: local independent.py and primary audit.py each executed twice with byte-identical results; counts in verification.json. Finite tests are regression checks only. Known E and local source fixtures are outside H2, not new H2 witnesses. Lean draft under report directory, not active; lake unavailable (127), no kernel, axiom, official checker or submission. Compact report-only update; original H2 and roles unchanged.
