# Uniform Wieferich control from the earliest leaf-only prime-power packet

2026-12-11 JST. M (paper proof), finite synthetic arithmetic regression only, O (official targets open). Research main read at 968f6d7890010446e9b633675291b6666f463986, ledger blob f52abf45bf2d5b1e85daa7e668b612d24822f8b3. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and children .R2.H1/.R2.H2, unchanged; theorem is for its odd-e subset and applies to the broader single-five exact balance. Earlier official R2 read f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6; PR169273 merged reduction, not a complete proof. Targeted re-reading, not archive-wide priority or official-tree audit. Dependencies: ../prime-pair-anchor-radical-20261211/PROOF.md (blob 5341cc7ddb754e48fb4bf19530d065bca2f93dc4), ../odd-prime-power-leaf-obstruction-20261211/PROOF.md (b29f1d36ba548840e0e73bc40e119badce45723b), ../wieferich-matching-leaf-packets-20261211/PROOF.md (ec63c048b7861ae99095484b89eb51436552755d). The new point is a uniform bound on base-5 Wieferich valuation from ANY leaf-only prime-power layer, even if the first layer is not leaf-only.

## Setup and previous order estimate

Assume (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, a>=1, odd e>1, P distinct odd primes outside 5. Every ordinary prime has one supplier and its exponent in the LHS is one. Since 3 divides 5^e+1, 3 does not divide e (LTE), every other ordinary p=1 mod3, and every prime q|e satisfies q=1 mod6 (reduce (5^q+1)/6 modulo 3). For d=q^j|e, x=5^(d/q), Q_d=(x^q+1)/(x+1) is odd, 5-free and squarefree; its roots have ord_p(5)=2d (smaller order would duplicate supply in the denominator). Different prime-power packets have disjoint roots. A leaf-only packet has all roots either pure p=2^h-1, h odd prime >=3, or mixed p=2*5^w-1, w positive even: reciprocity for 5 forces mixed p=1 mod4, then modulo 3 forces even w. Let H=sum pure h, k=#pure, r=#mixed, W=sum mixed w, A_d=H-k, F=prod_(p|Q_d)(1+1/p). Exact product gives Q_d F=2^(H+r)5^W and 1<F<2.

Set A=2^44, ell(d)=bitlength(d), m=q if j=1 and m=q^(j-1) otherwise. The Matveev argument (previously used for squarefree d, then prime powers) gives
 min(m,ord_d(2),ord_d(5)) < A(1+ell(d)). (L)
Indeed put D=phi(d), rho=(6/5)Q_d/5^D for j=1, Q_d/5^D otherwise. |rho-1|<=5^-m, Lambda=rho F-1 is nonzero by the 3-valuation for j=1, the 2-valuation otherwise. Its multiplicative expression uses 2,5,6/5 with exponents bounded by 4d. Matveev as printed in Bugeaud-Mignotte-Siksek, Annals 163 (2006), Theorem 9.4, p989, https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf (page image and statement inspected), real field Q, heights <=1,2,2, implies ln|Lambda|>-10^12(1+ln(4d)). The constant 1.4*30^6*3^4.5*4<10^12. Also |Lambda|<=2*5^-m+8d/p_min (number roots <4d; F-1<=2 sum 1/p). Thus min(m,log2 p_min)<A(1+ell(d)); a pure root has ord_d(2)|h-1, a mixed root ord_d(5)|w, proving (L).

Every leaf-only prime-power packet has a mixed root. If all pure, with t=v2(q-1), each p>=2d+1 implies h>=t+2, hence p=-1 mod 2^(t+2). Q_d=1 mod4 forces even pure count, contradicting v2(Q_d-1)=t+1 (LTE). Each mixed w satisfies w^2<d/log2(5): write d=kw+r0, 0<=r0<w; p divides 2^k+5^r0, hence 2^k>5^w. Thus w<sqrt(d). Since ord_d(5)|w, lifting implies j<2u5, u_b=v_q(b^(q-1)-1).

## Aggregate mass and modular obstruction

For q>=2^14, lambda=log2(5) in (23/10,5/2). From Q_d>(5/6)5^D, 2Q_d<5^d, obtain H+r+lambda W>lambda(1-1/q)d-3 and H<lambda d. Distinct pure h give k<2 sqrt(d); distinct positive even w<sqrt(d/lambda) give r<sqrt(d)/2 and W<=d/(4 lambda)+sqrt(d/lambda)/2. Consequently A_d>lambda(1-1/q)d-d/4-4 sqrt(d)-3>2d; the last comparison at sqrt(d)>=128 follows from the positive increasing quadratic with coefficient (23/10)(1-2^-14)-9/4. Also A_d<=H<(5/2)d. In particular d does not divide A_d.

If u2>=j and u5>=u2+j, then every mixed root is 1 mod q^(u2+j). This follows from q|p-1, ord_q(5)|w and LTE. Also v_q(Q_d-1)=u5+j-1, because Q_d-1=x(x^(q-1)-1)/(x+1), q>=7, and x=5 mod q. Thus Q_d=1 mod q^(u2+j). Each pure root 2*2^z-1, z=h-1, has ord_q(2)|z, so 2^z=1 mod q^u2. Since 2u2>=u2+j, multiply the pure factors and discard quadratic terms. The binomial identity
 (q-1)(2^z-1)=z(2^(q-1)-1) mod q^(2u2)
follows by expanding (2^z)^(q-1)=(2^(q-1))^z. Summing yields
 0=2 A_d(2^(q-1)-1) mod q^(u2+j).
Hence q^j|A_d, contradicting the mass interval above. Therefore, for every leaf-only packet with q>=2^14,
 u2>=j => u5<u2+j. (V)

## New uniform local theorem

U=6A+1. For EVERY leaf-only prime-power packet q^j, u5<=U j.
For q<2^14 this is trivial from q^u5<5^(q-1), q>=7.
If q<=2A j log2 q, the same trivial inequality gives u5<6A j.
Otherwise m>=q>2A j log2 q>=A(1+ell(d)); (L) forces ord_d(b)<2A j log2 q<q for b=2 or 5. Lifting yields j<=u_b and ord_d(b)=ord_q(b); LTE gives q^u_b|b^ord_q(b)-1, so u_b<6A j. If b=5, done. If b=2, use (V) to get u5<(6A+1)j. No equality of the two valuations, first-layer leaf-only hypothesis, distribution conjecture or global complexity bound is needed.

## Global consequences

Let m_q=v_q(e), B_q count non-leaf-only layers among 1..m_q; sum B_q<=R5 (number of nonleaf true five-source roots) by packet disjointness. If no leaf-only layer, m_q=B_q. Otherwise earliest leaf-only layer j0<=B_q+1 gives u5<=U(B_q+1). Every layer j>=2u5 is non-leaf-only, so m_q<=2u5-1+B_q<=M(B_q+1) with M=2U+1. Thus
 Omega(e)<=M(omega(e)+R5),
 log e<=M(log rad(e)+R5 log Pmax).
The earlier prime-pair anchor theorem (R) gives rad(e)<=Pmax^(C+2 ceil sqrt(2R5)), C=150 A^2+30 A+1<2^96. Combining gives
 e<=Pmax^[M(C+2 ceil sqrt(2R5)+R5)].
In particular e<=Pmax^[M(C+5)(1+R5)] since ceil sqrt(2R5)<=2R5 for positive integral R5. This removes the previously assumed bound on max u5, including primes whose first layer is nonleaf. Any hypothetical odd-e sequence with e->infinity and bounded R5 must satisfy Pmax>=e^delta for a fixed explicit delta>0. This eliminates a genuine smooth-exponent regime; does NOT bound Pmax or R5. For literal even-e H2, e=bv with b=2 or4 and odd v>1: existing even-packet-nonleaf-rank theorem gives tau(v)<=R5, hence Omega(v)<=R5-1 and e<=4 Pmax^(R5-1). This is inherited, not new.

## Verification and scope

Executed Python exact integer/Fraction checks: squared Matveev constant comparison, 2^23<5^10, 5^2<2^5, quadratic positivity at 128 and positive derivative thereafter. Synthetic binomial and product congruences for q in [7,13,19,31,37,73,97,109,193,1093,3511], b=2,5, z=kr for 1<=k<20, r=ord_q b, and products with z in [r,3r,7r,11r] at mod q^(u_b+j), 1<=j<=u_b: 442 tests passed. Tests are not actual UPN witnesses and not a proof of general congruences. No Lean compilation or official checker. No new claim of global finiteness, uniform a, e, L, K or R5 cap. Prior radical anchor and even packet theorem used as research proof dependencies, not independently formalized. No assignment or old-fork mutation. Public original status checked https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean .
