# Quantitative low-charge packet counting via the closest normalized factor (2026-12-09)

Status M/C/O. Original H2 remains open. Exact E: (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod P, ordinary distinct primes P outside {2,5}. All original H2 restrictions retained; this local lemma actually needs only E. Related prior work: binary-packet-density-20261209, five-packet-density-20261209, unsigned-packet-cover-20261204, charged-order-quadratic-20261205, divisibility-transfer-20261205, zero-charge-quotient-rigidity-20261207. Ledger fetched, 5330 lines, blob 7051f5c887a780b19735cda6d50c361ce023d989; targeted comparison, not exhaustive independent reproof. The new argument does not need the prefix-forcing cutoffs or any smooth-core exception analysis.

## 1. Statement and normalization

For beta=2,gamma=5 take N=a; for beta=5,gamma=2 take N=e. Write N=b*u, b a power of 2, u odd, r=omega(u). For d|u take Q_d=Phi_(2d)(beta^b), complete ordinary-root descendant forest S_d, c_d=v_gamma(Q_d)+sum_{p in S_d}v_gamma(p+1), H_d=sum_{p in S_d}v_beta(p+1), F_d=prod_{p in S_d}(1+1/p). For beta=5 omit d=1 (its factor of 2 would enter c); for beta=2 include all packets. Unique ordinary supply makes all forests disjoint; Q_d F_d=beta^H_d gamma^c_d. In both cases 1<=F_d<2. Put N_L=#{d:1<=c_d<=L}, where L>=1 is an integer.

For every actual exact E,

    N_L <= P_L + 20 M L (1+r B_L),
    M=3L+4,
    P_L=(L+1)(3L+11+ceil(log2(L+1))),
    B_L=(L+1)(1+ceil(log2(10000(L+1)))).

In particular N_L <= 5000 L^3 (r+1)(1+log2(L+1)). All constants are effective; no bound on N,e,a,total cross charge, root count or forest depth.

Proof. Let R=rad(d), m=b*d/R, x=beta^(-m), f=Q_d/beta^(b phi(d)). Mobius identity gives f=prod_{z|R}(1+x^z)^mu(R/z). For finite signed product prod(1+t_i)^eps_i with eps_i=+-1, sum t_i=S<1, the product lies between 1-S and 1/(1-S); use prod(1-t_i)>=1-S. All z odd; sum x^z<=x/(1-x^2)<=2/3. Hence 1/3<=f<=3. Signature T=f F_d=beta^(H_d-b phi(d)) gamma^c_d belongs to S_L={beta^j gamma^c: j integer, 1<=c<=L, 1/3<=beta^j gamma^c<=6}, with <=5L members (ratio range 18, beta>=2). No T equals 1. Since denominator divides beta^max(0,-j)<=3*gamma^L, |T-1|>=1/(3*5^L).

## 2. Uniform local leaf window

Partition a complete forest into ascending paths by selecting one child at each nonleaf. Each path starting at a leaf lambda has abundance <=(lambda+1)/(lambda-1) by telescoping against labels 2^i(lambda-1)+1; actual consecutive labels grow at least 2p-1. Leaf lambda+1=beta^h gamma^w with 0<=w<=L (h>=0, and the actual 2-adic exponent is positive). For leaves all >B, sum of path excesses <=4 sum_{w=0..L, beta^h gamma^w>B+1} beta^(-h)gamma^(-w)<8(L+1)/(B+1), by geometric summation over h>=0 for each fixed w. Distinct leaves give distinct pairs. If this sum S is <1, F_d-1<=S/(1-S).

Consequently if 0<z<18 and F_d-1>=z/18, some actual leaf is <=512(L+1)/z: otherwise S<z/64 and F_d-1<z/(64-z)<z/18. If also F_d-1<=18z, every vertex p satisfies p>=1/(18z) because F_d>=1+1/p. The forced leaf thus has lambda+1 in [1/(18z),(512(L+1)+18)/z], ratio <10000(L+1). For each w<=L at most 1+ceil(log2(10000(L+1))) possible h. Therefore there are at most B_L candidate leaf labels, independent of z. Any collection of disjoint packets with the same z and these inequalities has <=B_L members. This argument counts possible integer smooth labels, not presumed primes.

## 3. Large m and closest-packet counting

For m>M=3L+4, x<=1/4 and |f-1|<=2x<1/(6*5^L). Because T>=f, T cannot be below 1, so T-f>=1/(6*5^L), F_d-1>1/(18*5^L). Apply the leaf upper bound with z=5^(-L). Every such packet has a leaf <=512(L+1)5^L, so lambda+1<=1024(L+1)2^(3L). The number of possible h for each w<=L is at most 3L+11+ceil(log2(L+1)). Disjointness bounds ALL large-m packets by P_L.

For m<=M, classify by (b,m,mu(R),T). There are <=2M pairs (b,m) since b is dyadic and divides m (sum floor(M/2^k)<=2M); hence <=20ML classes. Fix a nonempty class. Choose the actual packet R_* with maximum f_* (all actual f<=T). Count it separately. For any other R, let ell be the smallest prime in the symmetric difference R triangle R_*. It belongs to the r primes dividing u. Both radicals have the same Mobius sign, so all earlier factors agree and the first ratio factor at ell is 1+y or its inverse, y=x^ell<=1/8. All later odd exponents have total x^z<=y/3. The ratio in the direction with leading 1+y therefore lies between (1+y)(1-y/3)>1+y/2 and (1+y)/(1-y/3)<=1+2y. Thus different R have different f and

    y/6 < f_*-f <= 6y.

Let delta_*=T-f_*>=0 and z=delta_*+y>0. We obtain z/18 <= (T-f)/f = F_d-1 <=18z using 1/3<=f<=3. Since F_d<2, z<18. The same ell within the class gives the same z, and Section 2 bounds the number of its packets by B_L. There are at most r choices of ell, giving 1+rB_L per class. The maximum packet is counted even if its forest is empty and f_*=T (e.g. the binary Q_1=5 case); no rational core exclusion is needed. This proves the displayed bound for every L.

Constants: M<=7L, P_L<=30L^2, B_L<=32L(1+log2(L+1)); hence the simpler coefficient 5000 is valid.

## 4. Power saving for the original H2

Use a=b*u,e=b5*v, u,v odd, X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1)=floor(X log2 5), 1<=X<=e, Y<3X. Let C count positive binary packets. For the five-source nonbase packets D=tau(v)-1, every c_d=H(S_d)>=1 by the ordinary nonempty cyclotomic factor. For either source let D denote the positive packet count, Z the total transfer (binary C and X; five D and Y). Always D<=Z. Prior binary charge covers under the original H2 imply 2^omega(u)<=2(C+1), tau(u)=O((C+1)^2), Omega(u)=O(C+1). For five side 2^omega(v)<=tau(v)=D+1. Thus in either case r+1<=2(1+log2(Z+1)). The covers are inherited, not newly kernel verified.

When D>=1, set L=ceil(2Z/D)<=3Z/D. At least D/2 packets have charge <=L, since their summed charge is <=Z. Also 1+log2(L+1)<=3(1+log2(Z+1)). Substitute these in the quantitative lemma:

    D/2 <= N_L <= 5000*(3Z/D)^3*2(1+log2(Z+1))*3(1+log2(Z+1)).

Therefore D^4<=1620000 Z^3 (1+log2(Z+1))^2, and

    D <= 36 Z^(3/4) sqrt(1+log2(Z+1)).

D=0 is trivial. This gives C=O(X^(3/4)*sqrt(log(X+2))), tau(u)=O(X^(3/2)*log(X+2)), Omega(u)=O(X^(3/4)*sqrt(log(X+2))), 2^omega(u)=O(X^(3/4)*sqrt(log(X+2))), tau(v)=O(X^(3/4)*sqrt(log(X+2))). In particular both source mean positive charges grow at least as Z^(1/4)/[36 sqrt(1+log2(Z+1))] along Z divergence (where D>0). This replaces qualitative little-o with explicit power savings, while retaining all exponent and parity branches. No bound on actual exponent prime values at fixed X: fixed e and bounded-X a-divergence remain OPEN, as does the unrestricted high-average-charge branch. No completion percentage is inferred.

## 5. Verification and provenance

A standard-library Python script was executed locally; log: closest_gap_controls=2800, constant_profiles=2000, genuine_count_controls=30, genuine_packets=6, known_E_outside_H2=3, large_m_cutoffs=16, leaf_tail_and_interval=96, normalizations=410, radical_ratio_pairs=560, signatures=544, TOTAL_CONTROL_GROUPS=6465, PASS. Counts are check groups and overlap (synthetic controls included); not H2 solution enumeration. Actual known E controls (a,e)=(2,1),(6,1),(18,4) are outside H2. Script separately verifies exact cyclotomic normalization via integer quotient recursion, rational gap, tail, signatures and real source closure. The prior report's numerical claim of 6555 checks lacks a separately retained executed script/log in this interaction and must not be treated as a fresh verified run; this new run is independent evidence for the new lemma, not a replay of that prior count. No Lean kernel or official checker result, no old-fork write, no assignment change or official submission. Public #1052, FormalConjectures and outside working report rechecked; Subbarao-Warren fixed-prime-count result does not imply fixed-e finiteness. Graham-type path bounds inherited from earlier work. New argument elementary; no claim of exhaustive historical or worldwide priority audit.
