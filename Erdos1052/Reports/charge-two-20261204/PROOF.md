# Erdős 1052 — exclusion of all binary primitive charges at most two

2026-12-04 JST. Assigned problem `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` remains open. New results relative to the locally available records: (i) total binary charge X=6 is impossible in the H2 range; (ii) **no exact balance in the H2 range can have every primitive binary cyclotomic charge <=2**, with no cap on total X, either exponent, or any forest quantity. This improves the preceding all-unit-charge exclusion, but does not bound the maximum charge from above and does not close the original H2. The proof uses the earlier exact 5/4 gap certificate (replayed byte-identically here). All new inequalities are elementary.

## 1. Exact setup and necessary earlier facts

Let a,e>0, e>=41, 8 not dividing e, and P a finite set of distinct primes other than 2 and 5 satisfying

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p. (E)

These are necessary conditions in the assigned H2; no additional congruence exclusions are needed below. At every ordinary prime (not 2,5), the valuation on the right is exactly one if it belongs to P and zero otherwise. Hence it has precisely one supplier on the left, with multiplicity one. Children of an ordinary prime p are the ordinary prime factors of p+1, all smaller than p. The finite ordinary forest splits into disjoint complete source forests D2,D5. A union of complete source components and its complement are both downward closed. Write h(p)=v2(p+1), t(p)=v5(p+1), F(S)=prod_{p in S}(1+1/p), and

    X=v5(2^a+1)+sum_{p in D2} t(p),   Y=sum_{p in D5} h(p).

Since v2(5^e+1)=1, cancellation gives

    F(P)=2/[(1+2^-a)(1+5^-e)]<2,
    F(D2)=5^X/[2^Y(1+2^-a)],
    F(D5)=2^(Y+1)/[5^X(1+5^-e)],
    2^Y<5^X<2^(Y+1),  1<=X<=e,  2X<=Y<=a.                (1)

The strict inequalities follow from F(D2),F(D5)>=1. The dyadic valuation of (E) gives sum_P h(p)=a. For e odd, e=2 mod4, or e=4 mod8, respectively, D5 contains the complete frozen tree {3}, {13,7}, or {313,157,79}: the source divisors are 6,26,626, and each comes from an odd-multiple exponent. These trees have dyadic costs 2,4,6 and abundances 4/3,16/13,320/313. Thus F(D5)>=320/313, F(D2)<313/160.

For X=1,2,3, (1) forces Y=2,4,6 respectively. If the mandatory tree costs more than Y, contradiction. If it costs exactly Y, no other ordinary vertex can be in D5, so 5^e+1 must equal 6,26,626 respectively, forcing e=1,2,4. Indeed each mandatory tree root is the only ordinary root then and v2(5^e+1)=1. In the other cases Y exceeds the cost: X=2,3 with e odd, or X=3 with e=2 mod4. Their upper F(D5) values 32/25,128/125 are below the relevant mandatory abundance. Therefore X>=4 and a>=8.

The earlier `charge_gap` theorem (replayed in `prior/`) states: if S is a union of complete source tree components with sum_S t<=1, then in this range

    |F(S)-5/4|>1/4096.                                      (2)

Its proof covers all labels by an unrestricted path-tail bound, not a numerical cap on actual primes. We rely on that mathematical proof and the two independently executed certificates; `prior/PROOF.md` and the exact scripts are included. No new Lean acceptance is inferred. We independently rederive the other needed cyclotomic and pure-packet facts below.

For a path of ordinary primes starting at leaf p, adjacent increasing labels p,q satisfy q>=2p-1. Put U(p)=(p+1)/(p-1). Cross multiplication gives (1+1/p)U(q)<=U(p). Select one child at each nonleaf: the resulting disjoint paths start at distinct actual leaves and cover the forest. Consequently F(S)<=prod_{leaves p}U(p). A leaf satisfies p+1=2^h 5^t, h>=1,t>=0. For x_i in [0,1], prod(1-x_i)>=1-sum x_i; in particular a family of leaf U factors is bounded by the reciprocal of 1 minus the sum of 2/(p+1) when that sum is <1. These facts also apply to a complete union of components.

## 2. New exclusion: X=6 (unconditional in the H2 range)

Suppose X=6. Since 2^13<5^6<2^14, (1) gives Y=13. Also F(D5)<2^14/5^6=16384/15625, which is less than both 4/3 and 16/13. Therefore e=4 mod8. The complete frozen five-source tree B={313,157,79} contributes abundance 320/313 and dyadic cost 6. Its complement T=D5\\B within D5 is a complete union of the other source components, with dyadic budget 7. Exact cancellation gives

    F(T) = (80128/78125)/(1+5^-e).                         (3)

Because 1+1/37>80128/78125, every p in T must be >37. The label 79 is already supplied in B. The only possible ordinary prime leaves with 37<p<595 other than 79 are 127,199,499, with h=7,3,2 respectively. This small list is exhaustively obtained by factoring the even smooth numbers 2^h5^t<=595; two implementations below independently certify the list. For each listed leaf, 594<=h(p-1). For every p>=595 this inequality also holds because h>=1. Hence for every leaf of T,

    U(p)=1+2/(p-1)<=1+h/297<=(298/297)^h.

The last inequality is Bernoulli's inequality for integer h. Disjoint path caps now give, without any cutoff on the size of T or on its five-valuations,

    F(T)<=(298/297)^7 < (80128/78125)/(1+5^-41) <= F(T).

The strict middle comparison is exact integer arithmetic (verified twice). Contradiction. This proves X!=6 for every (E) in the range, including when some primitive charges are unbounded. It is used below to close a remaining infinite class, not claimed as an a upper bound by itself.

## 3. Packet identities and high-normalization restrictions

Write a=b*u, b=2^v2(a), u odd. For each d|u put

    A_d=Phi_(2bd)(2), D=b*phi(d), m=b*d/rad(d), f=A_d/2^D.

Then 2^a+1=prod_{d|u} A_d and the complete ordinary descendant forests S_d of distinct factors are disjoint by (E). Set W_d=v5(A_d)+sum_{S_d} t(p), H_d=sum_{S_d}h(p), z=D-H_d. Exact cancellation gives

    X=sum_{d|u} W_d,     F_d=F(S_d)=5^W_d/(2^z*f),    1<=F_d<2.   (4)

A factor with no ordinary primes is allowed (e.g. A_1=5 for b=2). By Möbius inversion (or the cyclotomic factorization),

    f=prod_{v|rad(d)} (1+2^(-mv))^mu(rad(d)/v).

For m>=2 put s=1/(2^m-1). Because the exponents v are distinct, the sum of the terms 2^(-mv) is at most s. The product and reciprocal therefore both lie in [1-s,1/(1-s)] by the elementary product bound. For m>=13, W_d=1 forces z=2: z<=1 makes F_d>2 and z>=3 makes F_d<1. Then |F_d-5/4|<=(5/4)/8190<1/4096, contrary to (2). Thus

    m>=13 => W_d!=1.                                      (5)

For m>=6, W_d=2 forces z=4: z<=3 makes F_d>= (25/8)(62/63)>2, while z>=5 makes F_d<= (25/32)(63/62)<1. With z=4,

    F_d >= (25/16)(62/63)>3/2.                            (6)

In any actual solution, two disjoint packets with F>3/2 cannot coexist since their product exceeds 2. We will use (6) to rule out a second such packet; (5) removes the remaining charge-one possibility when m>=13.

## 4. Pure prime-power packet: rederived forced leaf and forced parent

Only prime-power packets d=r^j, r odd prime, j>=1, are needed here. Their normalized factor is f=(1+x^r)/(1+x), x=2^-m, m=b*r^(j-1), by the odd quotient formula. Suppose W=0 and m>=2. Since 1/(1+x)<f<1, (4) forces z=0: z>=1 yields F<1 and z<=-1 yields F>2. Therefore

    1<F=(1+x)/(1+x^r)<1+x,
    F>=(1+x)(1-x^3/(1-x^2))=:L(x).                      (7)

Every ordinary p in the packet exceeds 2^m (as 1+1/p<=F). In particular 3 is absent, and no ordinary vertex is 2 mod3 since it would supply 3. Every leaf is 2^h-1 with h an odd prime: if h composite, 2^h-1 is composite; h=2 would give 3. If no leaf has h=m+1, all possible leaf exponents are odd and >=m+2. Their sum of 2^(1-h) is <=(2/3)x. The path caps would give F<=1/(1-2x/3). For 0<x<=1/4, L(x)>1/(1-2x/3): after clearing positive denominators and dividing by 1+x the strict inequality is x(1-3x-x^2+2x^3)>0 (use 1-3/4-1/16>0). Thus

    W=0, m>=2 => leaf p=2^(m+1)-1 is prime, m+1 prime and m even.

If m>=6, the selected path from this leaf must begin with q=2p-1. Otherwise it stops or its next parent has q+1=k*p with even k=2 mod3, because p,q are 1 mod3. Hence k>=8, q>=8p-1. The path cap is at most (1+1/p)U(8p-1)=8/(8-5x), including the stopping case. The remaining leaves have odd exponents >=m+3, giving total sum of 2^(1-h) <=x/3. This would yield F<=24/[(8-5x)(3-x)]. But L(x) exceeds that quantity for 0<x<=1/64: cross multiplication and division by 1+x gives x(1-19x-x^2+18x^3-5x^4)>0. So the first parent must be prime q=2^(m+2)-3. These are the earlier pure-packet restrictions, independently rederived for exactly the prime-power case used below.

## 5. Main theorem: no balance with all W_d<=2

Assume for contradiction W_d<=2 for every divisor d|u. Treat all powers of two b.

### 5a. b=1 (odd a)

Here A_1=3, W_1=0, F_1=4/3, so every other packet has F<3/2. No prime r in {3,5,7,11,13} divides a: if it did, 2^r+1 divides 2^a+1 (odd quotient). For r=3 this repeats 3; for r=5,7,11,13 the root supply includes 3 and respectively 11,43,683,2731. The last four chains end at a second supply of 3 (11+1=12,43+1=44,683+1=684,2731+1=2732). These are exact small integer certificates. Thus all odd primes dividing a are >=17.

If r^2|a, its packet m=r>=17 cannot have W=1 by (5), or W=2 by (6) and the frozen base packet. W=0 would require m even by Section 4, contradiction. Therefore u is squarefree. For each r|u, r prime, f=(2/3)(1+2^-r). If W=0, (4) forces z=0 and F=(3/2)/(1+2^-r)>=16/11. But 3 is frozen in the base, and every leaf of this pure packet is Mersenne with exponent odd prime >=3. The possible exponents 3,5,7 and all odd >=11 give total path cap

    (4/3)(16/15)(64/63)/(1-1/768)=1048576/724815<16/11.

Here the tail is the geometric sum over odd exponents >=11, so no actual leaf cutoff is imposed. Thus W cannot be zero. If W=1, z<=2 gives F>3/2, z>=3 gives F<1. If W=2, z<=4 gives F>3/2 and z>=6 gives F<1. Hence each such prime packet has W=2,z=5 and

    F_r=(75/64)/(1+2^-r)>7/6.

Three distinct r would give F(P)>(4/3)(7/6)^3>2. With no r, X=0, and with one r, X=2, both impossible. With exactly two r,s, the only remaining packet is d=rs. Its f=(3/2)(1+2^(-rs))/[(1+2^-r)(1+2^-s)] lies strictly between 5/4 and 3/2 (use r,s>=17). W=0 would force 2^-z>=2 and F>=4/3, giving total >2 with the three preceding factors. W=1 is impossible: z>=2 gives F<1, z<=1 gives F>=5/3>3/2. Thus W_rs=2, and the total is X=0+2+2+2=6, excluded by Section 2. This closes all odd a in the charge<=2 class, including arbitrarily large primes r,s.

### 5b. b=2

Here A_1=5 gives W_1=1, F_1=1. The d=3 packet, when present, is 13->7 with W=0, F=16/13. The d=7 packet is impossible: 2^14+1=5*29*113, and both 29 and 113 supply 3. The d=5 packet, when present, has A_5=205=5*41 and complete ordinary tree {41,3,7}, so W=1 and F=64/41>3/2. It cannot coexist with d=3 because 7 is supplied twice.

For a prime r>=11 dividing u, f=(4/5)(1+2^(-2r)). If W=0, then z=0 and F=(5/4)/(1+2^(-2r)) lies in the forbidden band (2); its distance from 5/4 is <(5/4)2^(-22)<1/4096. If W=1, (4) forces z=2, F=(25/16)/(1+2^(-2r))>3/2. If W=2 it forces z=4, F=(125/64)/(1+2^(-2r))>5/3. The other z values give F<1 or F>2 by direct comparison. Therefore at most one prime r>=5 can divide u. Also, as soon as any such prime packet occurs, all other packets with m>=13 must have W=0: (5) removes W=1 and (6) removes W=2 by the other factor F>3/2.

The d=9 packet, if present, has A_9=4033=37*109. It supplies 19 from 37, 11 from 109, and 3 from 11. Both 19+1 and 109+1 contribute a factor 5, so W>=2 and hence W=2 under the cap. Its m=6 and (6) yields F_9>3/2. Consequently it cannot coexist with any prime packet r>=5.

The possibilities now exhaust u:

* u=3^j (including j=0): W_3=0 if present; W_9=2 if present, and every higher packet m>=18 has W=0 by (5),(6) and F_9>3/2. Thus X<=3.
* u=5^j, j>=1: no other odd prime is possible as above. For d=25, m=10, W<=1 by (6) and F_5>3/2. Every higher packet m>=50 has W=0. Thus X<=1+1+1=3.
* u=3^epsilon*r^j with r>=11 prime, j>=1, epsilon in {0,1}: no other odd prime is possible and epsilon<=1 since d=9 cannot coexist with d=r. All d containing r^2 have m>=2r>=22, hence W=0. If epsilon=0, only d=1,r can carry charge, so X<=3. If epsilon=1, W_r cannot equal 2: F_r>5/3 together with F_3=16/13 gives >2. Thus W_r=1. The d=3r packet has f=(5/4)(1+4^(-3r))/[(1+4^-3)(1+4^-r)], strictly between 1 and 5/4 (direct bounds at r>=11). If W_3r=2, z>=5 gives F<1, otherwise F>=5/4. This last value together with F_r>3/2 and F_3=16/13 gives >2. So W_3r<=1. Then X<=1+0+1+1=3.

Every case contradicts X>=4. This part does not use the previous v5(source)<=1 theorem; in particular the r=5 case is explicitly covered rather than assumed absent.

### 5c. b=4 or 8

These dyadic layers are impossible outright. 17|2^a+1 when b=4 and 9|17+1. 257|2^a+1 when b=8, 257+1=2*3*43, 43+1=4*11, 11+1=4*3, hence 3 is supplied twice. Both contradict (E).

### 5d. b>=16

Every m>=b>=16. The base packet A_1=2^b+1 has f=1+2^-b. W=0 would require 2^-z>=2, hence F_1>=2/(1+2^-b)>313/160, contrary to F(D2)<313/160. By (5) W_1 cannot equal 1, so W_1=2 and F_1>3/2. If u>1 choose an odd prime r|u. Its d=r packet has m=b. It cannot have W=1 or2 by (5),(6) and F_1>3/2. But W=0 is also impossible: Section 4 forces both 2^(b+1)-1 and 2^(b+2)-3 prime. Write b=2^t,t>=4. If t is odd, b+1 is a proper multiple of 3. If t=2 mod4, b+1 is a proper multiple of 5. In either case b+1 is composite, so 2^(b+1)-1 is composite by the elementary power factorization. If t=0 mod4, then b=1 mod5 and even, so b=6 mod10; 2^(b+2)-3 is divisible by 11 (2^10=1 mod11 and 2^8=3 mod11), and larger than 11. This contradicts the forced parent. All t are covered. Therefore u=1; but then X=W_1=2<4, contradiction.

Combining all cases proves

    Every solution of (E) with e>=41 and 8 not dividing e has
    max_{d|u} W_d >= 3.                                    (8)

Equivalently the complete infinite class W_d<=2 for all d is empty. No bound on a,e,X or the number or sizes of cyclotomic factors was assumed. This extends the earlier W_d<=1 exclusion; it is not a proof of a global upper bound on a. The residual maximum-charge>=3 class contains both bounded-X and unbounded-X regimes.

## 6. Scope, reproducibility, and next obligation

The 10 earlier mounted ZIP manifests were checked. The earlier exact 5/4 gap certificate was rerun, both outputs byte-identical to the saved files. The new scripts check the small prime and leaf certificates and all rational endpoints in the case analysis using two implementations. Finite tests of these arithmetic inequalities do not replace the general symbolic argument. No finite scan of e or a is used as a purported absolute bound. In particular the exclusion X=6 is obtained with a dyadic budget and an all-label path inequality, not a factorization sweep. The prior gap is essential to (5) and the pure b=2 prime packet exclusion; the present proof is not an independent replacement for it.

The new approach suggested by this proof is to apply weighted path caps with the exact dyadic cost of the five-source complement rather than only its cardinality. For W>=3, new charge values can yield abundance very close to 1, and (6) no longer controls their coexistence; there is no proof that this larger class reduces to finitely many X. Both bounded X (with X>=4, X!=6) and unbounded X remain open in general. No progress percentage is assigned. No claim of global novelty relative to external researchers.

Official target and dependency pins are recorded in `UCRT64.md`; the exact official parent source and checker are not present. Lean arithmetic candidates only, no formalization of the full forest argument or official H2. GitHub calls/push/PR/lease/beat and remote ledger updates were not performed under the specific suspension instruction. The pending local ledger entry is included.
