# Flat cyclotomic packets: low five-charge anchors and strengthened divisor budget (2026-12-08 JST)

Status M (mathematical derivation), C (exact rational arithmetic checks), O (H2 remains open). No new Lean kernel certification, official submission, or absolute exponent bound. Exact target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Start ledger blob 4090b187c5b3ab3cd3aaedf7aa8d4c558bc7e358. Recursive inventory of 3161 Erdos1052 files inspected; relevant past proofs and initial ledger section reviewed, not every archived file re-proved or worldwide priority established.

## Exact setting and path bounds

E(a,e,P): (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, P distinct primes outside 2,5. Each ordinary prime is supplied exactly once and every vertex's ordinary children strictly decrease. Complete source forests are disjoint. For a complete forest S, F(S)=prod_{p in S}(1+1/p), W(S)=sum v5(p+1). All ordinary leaves have form 2^h 5^w-1 with h>=1, w>=0. Partition S into upward paths starting at distinct leaves by selecting one child at each internal vertex. For a path from ell, F(path)<=(ell+1)/(ell-1), by induction on path length using next p>=2q-1 and (1+1/q)(p+1)/(p-1)<=(q+1)/(q-1). This is a Graham-type path argument already used in the archive.

If 3 and 7 are absent, pure leaves are 31,127 or Mersenne primes with odd prime exponent h>=13. The upper tail sum of 2^(1-h) over odd h>=13 is 1/3072. Using prod(1-z)>=1-sum z, pure leaf paths have combined contribution at most
C0=(16/15)(64/63)(3072/3071).
When W(S)<=1 at most one mixed leaf exists, and its smallest possible label is 19 (2*5-1=9 is composite). Hence F(S)<=C0*10/9=2097152/1741257<159/128. If |F(S)-5/4|<=1/128 then 3 is absent because 4/3>5/4+1/128. Thus 7 must occur.

If 3 is absent, every ordinary vertex is 1 mod 3 by closure. Each path edge multiplier (p+1)/q is even and 2 mod 3. The path from leaf 7 has contribution at most (16/13)(52/51): if the first parent is not 13, it is >=55 and the cap is (8/7)(56/54); if it is 13, the next parent cannot be 25 and is >=103, giving the stated cap. Stopping earlier also obeys it. For W<=3 a mixed leaf satisfies h+w odd: w=1 allows 19 then >=79; w=2 starts at h=1 giving composite 49 then >=199; w=3 has h even and >=2 giving >=499. At most one leaf is 19, all other mixed leaves >=79. Therefore in a 3-free forest,
W<=2 => F<=B2=(16/13)(52/51) C0 (10/9)(40/39)=5368709120/3463360173 <635/408;
W<=3 => F<=B3=B2*(40/39)=214748364800/135071046747 <3175/1632.
Exact rational comparisons independently evaluated with Python Fraction (all true). These bounds do not truncate actual prime labels or path lengths.

## Packet theorem (all m>=8)

Write a=b*u, b=2^v2(a), u odd, Q_d=Phi_(2bd)(2)=Phi_(2d)(2^b), d|u. Let R=rad(d) (rad(1)=1), m=bd/R, D=b*phi(d), c_d=v5(Q_d)+W(S_d), H_d=sum_{p in S_d} v2(p+1). True ordinary supply implies the complete packet forests S_d are mutually disjoint and disjoint from the five source. Exact cancellation: Q_d F(S_d)=2^H_d 5^c_d. In particular X=sum c_d<=e. Normalization f_d=Q_d/2^D=prod_{v|R}(1+2^(-mv))^mu(R/v). Put x=2^-m. For m>=8 sum_{v|R} x^v <=x/(1-x^2)<1/255. The product bounds imply 254/255 < f_d < 255/254. Since 1<=F(S_d)<2, the dyadic multiple 5^c_d 2^(H_d-D) lies strictly between 254/255 and 510/254. For c_d=1,2,3 the only possibilities are 5/4,25/16,125/64 respectively (compare their adjacent halving and doubling). In the first case F differs from 5/4 by less than 1/128, hence 7 belongs to S_d. In the other two cases F>(254/255)*(25/16)=635/408 or F>(254/255)*(125/64)=3175/1632 respectively. Since W<=c_d, the bounds B2,B3 force 3 in S_d.

Consequently among ANY N positive-charge packets with m>=8, at most one can have c_d=1 and at most one can have c_d in {2,3}. The combined charge is >=max(N,4N-5). If 3 is already occupied outside the selected packets, the bound improves to max(N,4N-3); if 7 is occupied, max(N,4N-2); if both are occupied, 4N. This is an all-size mathematical inequality, not a finite exclusion.

## Application to high dyadic a

For k=v2(a)>=3 and 8 not dividing e, the prior proof divisibility-transfer-20261205/PROOF.md M4 establishes positivity of every even-radical packet and every squarefree odd-radical packet. For odd u=prod q^j_q, t=omega(u), their count is C(u)=[prod(1+j_q)+prod(1-j_q)]/2+2^(t-1) for t>=1; C(1)=1. All m>=b>=8. Thus X>=max(C(u),4C(u)-5), in particular e>=4C(u)-5 and 2^omega(u)<=(e+5)/4. This last count is not an upper bound on the actual prime values or a.

The base Q_1=2^b+1 is 5-free and is 2 mod3. Hence at least one prime divisor is 2 mod3 and supplies 3 in S_1. Every packet other than S_1 is therefore 3-free. For odd-multiple comparable actual E balances a'=ra with same k>=3 and 8 not dividing e', previous intrinsic forest inheritance yields X'-X=sum of new packet charges. With Delta=C(u')-C(u), all new selected positive packets are 3-free and at most one has charge 1. Hence X'-X>=max(Delta,4Delta-3). If 7 belongs to the inherited binary source forest or the new five source forest, X'-X>=4Delta. These improve the former Delta inequality; no bound on X' is assumed.

## Exact checks
Python Fraction evaluated C0*10/9=2097152/1741257=1.2043897023816703 <159/128, B2=5368709120/3463360173=1.5501446144278914 <635/408, B3=214748364800/135071046747=1.5898919122337347 <3175/1632. Proof uses exact fractions, not rounded decimals. Reproducible code:
```python
from fractions import Fraction as Q
C0=Q(16,15)*Q(64,63)*Q(3072,3071)
B2=Q(16,13)*Q(52,51)*C0*Q(10,9)*Q(40,39)
B3=B2*Q(40,39)
assert C0*Q(10,9)<Q(159,128)
assert B2<Q(25,16)*Q(254,255)
assert B3<Q(125,64)*Q(254,255)
```

## Dependencies and limits
Graham, Unitary perfect numbers with squarefree odd part, Fibonacci Quarterly 27 (1989), 317-321, especially p318: https://www.fq.math.ca/Scanned/27-5/graham.pdf. Subbarao-Warren, Unitary perfect numbers, CMB 9 (1966), 147-153, doi:10.4153/CMB-1966-018-4 (fixed prime count and fixed 2-component finiteness); Wall results and bibliographic cross-check https://erdosproblemaday.com/report/1052; public problem https://www.erdosproblems.com/1052. Prior archive dependencies include divisibility-transfer-20261205, charged-order-quadratic-20261205, unsigned-packet-cover-20261204, low-transfer-cone-20261205, private-charge-gap-20261207, primitive-radical-gap-20261204, and recent protected-cyclotomic-cuts-20261208, quantitative-frontier-lifting-20261208 and pure-alphabet-contraction-20261208. Previous packet criterion used with its original hypotheses; not claimed new.

Neither bounded e nor bounded X gives absolute a from this result: arbitrarily large prime factors with few divisors, or growing dyadic scale, are not ruled out by a packet-count inequality. The k<3 branches do not follow from the high-dyadic count corollary. No general fixed-e finiteness proved. Full H2 and original #1052 remain open.
