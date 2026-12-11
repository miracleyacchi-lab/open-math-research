# Wieferich matching, cross-layer rigidity, and inverse mixed-leaf sieve

2026-12-11 JST. M/C/O: mathematical deduction, executed exact arithmetic, original H2 and its official R2.H1/R2.H2 remain OPEN. Start main ba31d2fb8fb3029b018bb6741958cc700ed8006d; latest read f046d6d18c9431c4bd69a6b545de258550c2e3f0. Exact R2 reduction reread, blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. The results concern the odd-e domain; the literal official predicates have not been changed. Credit mixed-leaf-bound-20261203 (M1/M2/M3/M4), root-coefficient-mass-20261209, odd-rank-absolute-count-gap-20261211, odd-prime-power-leaf-obstruction-20261211. Concurrent local-packet-complexity-20261211 preserved. Targeted comparison only, not a full historical or world-priority audit.

## 1. Definitions and size bounds

Use exact E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, P distinct ordinary odd primes outside5, e odd>1. Ordinary squarefree supply gives disjoint complete forests D2,D5. Since 3 occurs in 5^e+1, v3(e)=0 by LTE, every other ordinary prime is 1 mod3. Every exponent prime q|e is 1 mod6, by reducing (5^q+1)/6 mod3 (all its prime factors are ordinary and different from3). For odd d>1|e put Q_d=Phi_(2d)(5); each of its distinct prime factors p has ord_p(5)=2d, otherwise its supply duplicates that in a smaller packet. The forest of Q_d consists of those roots and all their descendants. A leaf-only packet means every true root is a leaf.

For a leaf-only packet all roots are pure p=2^h-1, h odd prime >=3, or mixed p=2*5^w-1, w positive even. Indeed for mixed p=-1 mod5, reciprocity implies (5/p)=1, so even order forces p=1 mod4 and h=1; p=1 mod3 then forces w even. Pure h must be prime by Mersenne factorization and p!=3. Let k and r be the pure and mixed counts, H=sum pure h, A=H-k=sum pure(h-1), W=sum mixed w, lambda=log_2(5). Distinct roots give distinct h or w within each type. For each mixed root p, w even implies 2^d=5^(-wd)=1 mod p. Write d=kw'+r' with w'=w and 0<=r'<w. Then p|(2^k+5^r'), implying 2^k>=p-5^r'>5^w. Thus w^2<d/lambda. This last fact is inherited and rederived.

For d=q^j with q prime>=4096, Q_d=(5^d+1)/(5^(d/q)+1) and (5/6)5^((1-1/q)d)<Q_d<5^((1-1/q)d). The exact leaf product identity is 2^(H+r)5^W=Q_d F, where F=prod_(p|Q_d)(1+1/p) in (1,2) by exact E. Therefore H+r+lambda W>lambda(1-1/q)d-log_2(6), and H<lambda d since 2Q_d<5^d. Distinct h imply k(k+2)<=H, and distinct positive even w<sqrt(d/lambda) give r<sqrt(d/lambda)/2 and W<d/(4lambda)+sqrt(d/lambda)/2. Using 23/10<lambda<5/2, d>=q>=4096 yields

    2d < A < (5/2)d,       0<=W<d/8.

For details, A>(41/20-5/(2q))d-3sqrt(d)-3>2d, because at sqrt(d)=64 the quadratic (1/20-5/8192)x^2-3x-3 is positive and increasing thereafter. W<(5/46+1/128)d<d/8. No leaf-count bound assumed.

## 2. NEW: exact equality of the two Wieferich valuations

For a prime q>=4096 dividing e assume Q_q leaf-only. Write u_b=v_q(b^(q-1)-1) for b=2,5, u=min(u_2,u_5), f_b=(b^(q-1)-1)/q^u. Every root is p=2b^z-1 with z=h-1 for pure and z=w for mixed. Since q|p-1, ord_q(b)|z, hence LTE gives q^u|(b^z-1). Two binomial expansions of b^((q-1)z) give

    (q-1)(b^z-1) = z(b^(q-1)-1) mod q^(2u).

Multiplying p over the packet and discarding all quadratic terms (each contains q^(2u)) gives (q-1)(Q_q-1)=2q^u(A f_2+W f_5) mod q^(2u). Since Q_q-1=(5/6)(5^(q-1)-1), division by q^u yields

    2 A f_2 = B f_5 mod q^u,     B=5(q-1)/6-2W.

B is integer since q=1 mod6. Section1 gives 2q<A<2.5q and 0<B<q. Thus both A and B are units mod q. Exactly one f_b divisible by q is impossible, so

    u_2(q)=u_5(q).

In particular a prime q that is Wieferich to exactly one of bases 2,5 necessarily contributes a nonleaf true root in its first layer Q_q. This excludes all such q>=4096, without any order-size premise or numerical upper bound. Combined with prior all-layer certificate q<=10^8 and prior window j<=2u_5-1, R5=0 implies every exponent prime q>10^8 has u2=u5; every repeated exponent prime must be simultaneously Wieferich with equal u>=2. If q is 2-Wieferich but not 5-Wieferich, ALL its prime-power layers contain nonleaf roots, by combining this first-layer result with the previous lifting window. Do not count first layers or higher layers twice with the existing R5 lower bounds. This is not an assertion that simultaneous Wieferich primes cannot exist, or that ordinary primes with u2=u5=1 are excluded.

## 3. NEW: congruence rigidity across early prime-power layers

Assume u2=u5=u. For every leaf-only layer d=q^j, 1<=j<=u, define A_j,W_j as above and B_j=(5/6)(q-1)q^(j-1)-2W_j. Since x=5^(q^(j-1))=5 mod q^u and x^(q-1)-1=q^(u+j-1) f5 mod q^(2u), the exact identity Q_d-1=x(x^(q-1)-1)/(x+1) gives the same linear relation

    2 A_j f2 = B_j f5 mod q^u.

Here both f2,f5 are units and (7/12-5/(6q))d<B_j<(5/6)d. For two such layers j,k with j+k<=u, the determinant A_j B_k-A_k B_j is divisible by q^u. Its absolute value is strictly less than (11/12+5/(3q))q^(j+k)<q^(j+k). Hence it vanishes: A_j/B_j=A_k/B_k. The same argument for two distinct candidate aggregate profiles in the first layer gives at most one feasible rational ratio A/B when u>=2. This is a genuine constraint on unbounded leaf counts and not just a finite prime scan. It does not eliminate all possibilities for that ratio or prove a bound on u.

## 4. NEW: arbitrary fixed multiplier extension, using BCZ

For each FIXED odd v>=1, every sufficiently large prime q with qv|e has the following implication: if Q_(qv) is leaf-only, then u2(q)=u5(q). This threshold is not claimed effective. The proof also applies for any fixed sole repeated odd prime beta=5 mod24, with beta in place of5; use lambda=log_2 beta, and require exact beta-balance, odd e, squarefree ordinary support. In that case 3 is a singleton source root and mixed w is even by mod3, h=1 by quadratic reciprocity as above.

Proof (write beta=5; identical with fixed beta). For q sufficiently large, q does not divide 2v or P(5) where P(T)=Phi_(2v)(T). Since Q_(qv)=P(5^q)/P(5), Taylor expansion mod q^(2u) gives Q_(qv)=1+D q^u f5 mod q^(2u), where D=5P'(5)/P(5)>0 is a fixed rational. Positivity follows by the logarithmic derivative: for every unit-circle root zeta, Re[1/(5-zeta)]>0. Same root-row linearization gives

    2 A f2 + 2 W f5 = (q-1)D f5 mod q^u.

All mixed root primes divide both 2^(qv)-1 and 5^(qv)+1, and their product divides the gcd because the primes are distinct. Thus W log5 <= log gcd(2^(qv)-1,5^(qv)+1) <= log gcd(2^(2qv)-1,5^(2qv)-1)=o(q) by the unconditional Bugeaud-Corvaja-Zannier gcd theorem for fixed multiplicatively independent bases, since v fixed. Consequently W=o(q). Cyclotomic Mobius normalization gives log_2 Q_(qv)=lambda (q-1)phi(v)+O(1) (absolute error bounded using sum 5^-f); leaf cancellation gives H+r+lambda W=lambda(q-1)phi(v)+O(1). Here k=O(sqrt(q)) by distinct pure heights and r<=W/2=o(q). Hence A/q -> lambda phi(v), a positive irrational (lambda=log_2 5). If u2<u5, reducing the congruence mod q implies q|A, impossible for sufficiently large q by this irrational limit. If u5<u2, it implies 2W=-D mod q. Write D=C/D0 in positive integers; then q|(2D0 W+C), strictly between0 and q eventually since W=o(q), contradiction. This proves the extension.

For a fixed odd core v and qv|e with unequal Wieferich valuations, as q->infinity all tau(v) distinct packets qd, d|v, contain a nonleaf true root. Uniformity over the finite divisor set follows by taking the maximum threshold. Thus the class with fixed v, e=qv, unequal valuations, and R5<tau(v) has bounded e, not necessarily bounded a. More generally v can be fixed as a divisor of e without restricting other exponent primes. No claim for v growing freely.

BCZ source: Bugeaud, Corvaja, Zannier, Math. Z. 243 (2003),79-84, DOI 10.1007/s00209-002-0449-z. Statement checked in Corvaja's survey, Theorem2: https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1710-01.pdf ; theorem also stated by Silverman, NYJM 10 (2004), p37, https://nyjm.albany.edu/j/2004/10-2.pdf . The original DOI link could not be opened in the current web lookup. The use is the ordinary equal-exponent gcd theorem, no moving polynomial or varying-exponent gcd assumption.

## 5. NEW: inverse mixed-leaf certificate and all-divisor count

Retain all original odd-e H2 filters. In particular no prime q dividing e is 3, 5 mod6, or among 7,13,19,31,37,11497,18013,11071 (the last three are removed only if prime). The exclusions 7,13,19,31,37 follow from the literal e mod 2q != q for odd e; q=5,29 are covered by 5 mod6. Suppose p=2*5^w-1 is an actual mixed true five-source leaf. Then w even positive, d=ord_p(5)/2 divides e and is odd. d divides the odd part of p-1. Remove the full powers of any forbidden primes from that odd part to get E(w). Then d|E(w), E(w)/d odd, so 5^E(w)=-1 mod p necessarily. The prime condition also implies 2 has odd order modulo p since w even.

Independent exact implementations screened every positive even w<=3000, with all prime trial divisors <=100000 and no rejection when p equals a tested divisor. Primary used recurrence for residue sieve, exact GMP pow of 2 with odd part of p-1 followed by 5^E(w). Independent enumerated trial-certified small primes, direct GMP divisibility of full p, and checked 5^E(w) immediately. Both return zero possible w. No large p is accepted as prime; every exclusion has a proper divisor or failed necessary congruence. The w<=10000 exploratory run timed out and yields no theorem. Result: every mixed true five-source leaf in literal odd-e H2 has w>=3002. Thus its packet index d satisfies d>lambda*3002^2>20000000, even if the packet also has nonleaves. This is NOT a claim to extend the previous first-layer prime cutoff beyond10^8, and it applies to mixed root leaves, not every mixed leaf in D2 or descendants.

Let X=v5(2^a+1)+sum_D2 v5(p+1) as before, so e-X=sum_D5 v5(p+1). By the earlier proved all-odd-divisor leaf-only theorem (mixed-leaf-bound-20261203 M2/M3, exact v2(Q_d-1)=1+v2(phi(d)) and v5(Q_d-1)=d/rad(d)), every nonbase leaf-only packet contains a mixed true leaf. The proof was read; its two-adic log argument is a mathematical dependency, not recompiled here. If T is number of leaf-only nonbase packets, choose one mixed leaf from each. Distinct roots imply distinct positive even exponents >=3002, hence

    e-X >= sum_(i=1)^T (3000+2i) = T(T+3001).
    R5 >= tau(e)-1-T.

R5 counts nonleaf TRUE roots, since different packets are disjoint. In particular if R5=0, e-X>=(tau(e)-1)(tau(e)+3000). This improves the earlier distinct even exponent count n(n+1) using the inverse certificate, not an upper bound for tau(e) independent of e-X. Without the all-divisor dependency the same inequality holds with Omega(e) replacing tau(e)-1 by using only prime-power packets (the mixed-leaf necessity follows by elementary LTE, as in preceding report). All rank, transfer, leaf and exception upper-bound problems remain open.

## 6. Reproduction and limitations

See VERIFICATION.md and the companion exact sources. Two complete executions of each of the three local checks matched byte-for-byte. 2380 row linearizations, 850 synthetic product identities, 170 first packet identities, 578 fixed-multiplier Taylor controls, 180 synthetic prime-power lift identities, exact rational constants. Independent inverse screen gives 1208 proper-divisor rejects and 292 congruence rejects, zero survivors. The controls are not genuine UPN witnesses and do not establish the algebraic theorems by testing. The local environment has no Lean/Lake executable. No kernel/axiom/official checker/submission, no official solved node or absolute a,e,L,K,X,R5 cap. New results cover odd e only; both literal parities and sibling retained unchanged in official definitions. No full historical reproof, lease/notes/competition audit, or measured percentage. New small source files; no caches/binaries published. Exact R2 source https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean . Original problem https://www.erdosproblems.com/1052 .
