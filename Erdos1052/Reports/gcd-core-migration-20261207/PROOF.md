# GCD core reconstruction and compulsory migrating ordinary primes

2026-12-07 JST. M (paper proof), C (arithmetic controls), O (assigned H2 open). Exact target blob b9ea54b770ec502f2dc5884bfa3e4178546b9985, unchanged, both e parities and all filters. Start ledger 5588d9a36b0d199b09b7a58954d7b353acd0b900, 4408 lines. Retrieved target and current ledger, including nested-prime-alphabet and concurrent global-anchor-visibility. Compared targeted earlier joint-uncoloured-core, stable-source-cores, leaf-packet-attribution, local odd-quotient packing, complete packet obstruction, source-divisor no-resurrection, approximate-overlap, signed-edit, and phase-loss results. Not an archive-wide reproof or worldwide priority claim.

## 1. Exact E, common upper hosts and core

Ordinary primes exclude 2 and 5. An exact E balance (a,e,P), a,e>=1, finite distinct ordinary primes P, satisfies
(2^a+1)(5^e+1) product_{p in P}(p+1)=2^(a+1)5^e product_{p in P}p.
F(S)=product_{p in S}(1+1/p). Thus F(P)=2/[(1+2^-a)(1+5^-e)]<2.
Each ordinary prime has one supplier, a source or a strictly larger ordinary parent. P is precisely the intrinsic ordinary closure of the two sources (otherwise follow larger suppliers indefinitely). Every ordinary true root's complete tree is intrinsic, and distinct trees within an exact host are disjoint.

For two exact E balances (a_i,e_i,P_i), suppose a third exact balance (A,E,P_*) satisfies a_i|A,e_i|E with odd quotients for i=1,2. This is a common exact upper host; it is not assumed to exist for arbitrary pairs. Each P_i is a union of complete true-root components of the host. Consequently the intersection consists exactly of common root components, whose roots are the ordinary factors of 2^g+1 and 5^h+1, g=gcd(a1,a2),h=gcd(e1,e2), by the usual plus-power gcd identity (the dyadic valuations agree). No cross-color root collisions in the host. Thus C=P1 intersect P2 is the complete intrinsic ordinary closure of Q=(2^g+1)(5^h+1), with unique supply, and C subset P_i. This remains true with an ordinary-admissible upper host if its ordinary forest abundance is <=2; for the proof below an exact host suffices.

Set s=min(a1 ln2,a2 ln2,e1 ln5,e2 ln5), r=min(g ln2,h ln5), R=max(g ln2,h ln5), d=exp(-s). From F(P1 union P2)<=2 and multiplicativity of F over intersections,
F(C)/2 >= (1+d)^(-4), so 0<1-F(C)/2<=4d.
The equality Q F(C)=2^(H+1)5^W follows by cancellation; H=sum ordinary row v2(p+1) (since v2(5^h+1)=1), W=v5(2^g+1)+sum ordinary row v5(p+1). Define T=2^(H-g)5^(W-h)=(1+exp(-r))(1+exp(-R))F(C)/2.
In particular |T-1|<=4 exp(-r), using s>=r and r>=ln2.
Also QF(C) is an integer and F(C)<2, giving 1-F(C)/2>=1/(2Q), hence exp(s)<=8Q<=32 exp(r+R). In particular
s<=g ln2+h ln5+ln32.
This last restriction is elementary and holds for every such pair, regardless of size. Bounded gcds forbid common exact upper hosts for endpoints with sufficiently large s.

## 2. GCD reconstruction at a polylogarithmic threshold

Let L=1+ln(4(g+h+2)). Then if s>10^23 L^2, the core itself gives an exact E balance (g,h,C). The gcd solution need not satisfy H2's extra filters; they are not silently inherited.

Proof. Since QF(C)<2Q, the absolute exponents of 2,5 in T are <=4(g+h+2). Use Matveev's rational theorem, Languasco–Luca–Moree–Togbe (2025), Theorem 2.1, https://doi.org/10.1007/s12188-025-00293-9, fresh HTML read. For T nonunit, ln|T-1|>-2e9 L. Indeed 1.4*30^5*2^4.5*ln2*ln5<2e9. A zero exponent can be omitted, or the one-base case bounded elementarily.

If r>3e9 L, the bound 4 exp(-r) contradicts that lower bound, and T=1.

Suppose r<=3e9 L. Consider V=T/(1+exp(-r))=(1+exp(-R))F(C)/2. Then |V-1|<=8 exp(-min(s,R)). Moreover V!=1: otherwise F(C)=2/(1+exp(-R)). If the larger gcd source is beta=5 this rational has v2=0, whereas F(C) has positive v2 (nonempty C, odd denominators). Nonemptiness follows from (5^h+1)/2>1 and coprime to 5. If the larger gcd source is beta=2, then g>=3 (since 2^g>=5^h), and 2^g product_C p would be unitary perfect with squarefree odd part not divisible by 5. Graham (1989), Fibonacci Quarterly 27 pp.317-322, classifies that case: 6,60,87360 only. None qualifies. Fresh PDF and screenshot of p317 checked: https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf.

Now apply Matveev to the at most three bases 2,5,1+exp(-r), with integer exponents H-g,W-h,-1. The latter rational has height <=r+ln2. The safe constant 10^12 follows from 1.4*30^6*3^4.5*1*2<10^12, including any zero-exponent omissions. Thus ln|V-1|>-10^12(r+1)L >= -4e21 L^2. If R>10^22 L^2 then s>10^23 L^2 makes the upper bound impossible. If R<=10^22 L^2 the elementary rational bound s<=2R+ln32 contradicts the hypothesis. Therefore the small-r case is impossible, and T=1 in all permitted cases. In fact H=g,W=h by multiplicative independence of 2,5. Substitution proves E(g,h,C).

No assertion that all solution pairs have an upper host. This is a gcd closure theorem for the stated pair class, not a universal descent or global finiteness.

## 3. Unconditional finite palettes of migrating ordinary vertices under bounded pairwise exponent gcds

This part does not assume containment, common upper hosts, bounded transfer, or bounded dyadic valuations. Take ANY family of distinct exact E balances with pairwise gcd(a_i,a_j)<=B and gcd(e_i,e_j)<=B for i!=j, B>=1. Put M=5^B+1,D=M!, and J=M D. The factorial is a safe denominator bound, not a primality claim.

For every complete genuine ordinary forest (finite, unique supply) split into ascending paths from distinct leaves by selecting one child at each internal vertex. Every next prime >=2p-1, and leaves ell satisfy ell+1=2^h5^w, h>=1,w>=0. A path contains at most one vertex in (2^j,2^(j+1)], and the number of paths meeting that shell is at most the number of possible leaves <=2^(j+1), bounded by (j+2)^2 (h+2w<j+2). Thus for integer m>=1
log F({p>2^m}) <= sum_{p>2^m}1/p <= (2m^2+12m+22)/2^m.
The last expression is the exact infinite geometric moment sum. No cutoff on actual prime or forest size.

First suppose both 2^-a,5^-e <=1/(16J). The small-label prefix C0=P intersect [1,M] has F(C0)<2 and denominator dividing D, so F(C0)<=2-1/D. Meanwhile F(P)>=2-4/(16J). It follows F(P)/F(C0)>=1+3/(8D) and log F(P minus C0)>1/(8J). Alternatively take a family with one fixed e<=B, and 2^-a<=1/(16J). The rational target R_e=2/(1+5^-e) has denominator <=M and F(C0)<R_e. Thus F(C0)<=R_e-1/J and F(P)>=R_e-2/(16J), giving again F(P)/F(C0)>=1+3/(8J) and log F(P minus C0)>1/(8J).

Choose any integer m with 2^m>M and (2m^2+12m+22)/2^m<1/(8J). Such m exists; this is a finite computable function of B, though enormous. Every eligible solution then has an ordinary prime p in the fixed interval M<p<=2^m. This follows by subtracting the uniform tail bound; it is not a finite search for possible solutions. Choose, for example, the least such p as a witness.

For any two distinct solutions in the family sharing the witness p, their ancestor true-root identities (source color beta in {2,5}, ordinary prime r>=p) cannot coincide. Indeed a common root in the same color would divide gcd(beta^n+1,beta^n'+1). If the ratios to gcd are not both odd, that gcd has no ordinary prime factor (1 or 2); otherwise it equals beta^g+1 with g<=B, so the root <=M<p. Contradiction.

Therefore if a_j->infinity in ANY family with both pairwise gcds <=B, extract a subsequence e_j constant or tending to infinity (in the constant case e<=B). The above finite-palette theorem forces one fixed ordinary p>M to occur in infinitely many distinct source-root components; after extracting a fixed source color, infinitely many distinct prime roots r>=p. This generalizes the bounded-X finite-leaf attribution idea to an unconditional ordinary-vertex witness in this bounded-pairwise-gcd regime, including unbounded X. The witness need not be a leaf and different witnesses may share a true root within one solution. It does NOT preclude moving suppliers.

For finite eligible families (both exponents above threshold or common fixed e<=B), there are at most L0=2^m-M witness classes, each class pairwise incompatible with any common odd-divisibility ordinary-admissible two-source host. Even without such a host definition, same witness forces distinct root/color, hence different source-component attribution. For N solutions, at least max(0,ceil(N(N-L0)/(2L0))) pairs have this conflict, by sum of squared class sizes. If one instead assumes the original true-root components are pairwise compatible (distinct root/color pairs have disjoint ordinary vertex sets), their finite union is a genuine forest. The sharper simple clique cap is N<40J: residuals above M pairwise disjoint, each log F>1/(8J), but log F of whole union <= sum_leaves 2/(ell-1) <= sum_{h>=1,w>=0}4*2^-h5^-w=5. This uses original component compatibility only, not admission of all extra lcm packets. A common admissible lcm source pair implies this compatibility when dyadic valuations agree; its existence is not asserted.

## 4. Verification and limitations

Actual executed Python stdlib exact checks, two identical runs: 3 known exact E balances (2,1),(6,1),(18,4) outside H2; 6 odd-divisor subsource checks; 14 ordered common-host intersection checks; 7200 plus-power gcd cases; 14400 rational envelope checks; 100 exact shell moment sums; 4 finite family rational gap checks; 2 analytic constant inequalities. Audit SHA256 acbc56dd1dd686f5e3b40d3815f4c8ca2132c263e71a138a23542bc910e6066d; output SHA256 7b5685d17c58802076acda1e4c6476d5267becef04abef422aafcd2ffe056510. Finite controls are not proofs of unbounded quantifiers, zero H2 witnesses. Local lean/lake absent. No new kernel acceptance, official submission, role/lease, automation, or old-repository mutation.

Public #1052 and Formal Conjectures open, freshly checked https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean. No whole-literature completeness claim. Next: bound or exclude migration of a fixed ordinary vertex to unbounded-order roots using actual source equations (especially bounded-charge branches), or handle sequences with unbounded shared exponent divisors. Do not infer an absolute A from these pair conditions. Original H2 and #1052 remain open.
