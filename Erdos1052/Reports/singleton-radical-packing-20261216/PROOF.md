# Singleton binary packets, radical defect and pure-denominator packing
2026-12-16 JST. Continuation of incoherent-period-budget-20261216. New elementary packet residue classification and period-index packing. In the odd-a single-five e=4 mod8 stratum, excludes the polynomial identity for all squarefree a except two 3 mod4 prime factors, under the pure-incoherent-denominator condition. Gives a necessary transfer bound in terms of a/rad(a) for a broad class, not an absolute X cap.

## 1. Setting
Retain the actual binary nonbase forest with root product (2^a+1)/3, all ordinary primes p=1 mod3, rows p+1=2^h 5^w product(children), integers h>=1,w>=0, h+w odd. The full source 2^a+1 is squarefree, 3 is its isolated base root. All prime divisors q of a satisfy q=1 mod6: 3 cannot divide a by LTE (or 9 divides 2^a+1 if 3|a). If q=5 mod6, then (2^q+1)/3=2 mod3, but every nonbase prime factor of this divisor of 2^a+1 is 1 mod3, contradiction. In particular q>=7 and q!=5. Assume a>1 (a=1 gives no nonbase forest). For each d|a let Q_d=Phi_(2d)(2). These packets are squarefree, pairwise coprime, >1, and all p|Q_d have ord_p(2)=2d. The order assertion follows from squarefree full source: the least odd half-order d' divides d; any factor in Q_d with d'<d would already occur in 2^d'+1, whose cyclotomic factors are among the other full-source factors. A prime in Q_d cannot have half-order larger than d since Q_d|2^d+1.

## 2. Classify singleton packets by residues, for ALL d|a
Write R=rad(d), m=d/R, r=omega(d). Since d odd, the integer packet has the exact expression
 Q_d = product_(z|R) (1+2^(mz))^mu(R/z).
Negative exponents in this product are interpreted as rational reciprocals. Modulo powers of 2 and modulo 5, all these factors are units (mz odd), so the same expression holds using modular inverses.

If m=1, only z=1 contributes modulo8, giving Q_d=3^mu(R)=3 mod8. If m>1 then m>=7, and Q_d=1 mod8. For a singleton Q_d=p, this forces respectively h=v2(p+1)=2 or 1. As h+w odd, m=1 requires w odd and p=-1 mod5; m>1 requires w even.

If any prime q|R is 1 mod4, pair z not divisible by q with qz. The two factors 1+2^(mz) and 1+2^(mqz) agree mod5, their signs opposite. Thus Q_d=1 mod5. Otherwise every q|R is 3 mod4. For each z|R the residue mz mod4 depends only on parity of omega(z); the Moebius signs alternate too, and there are 2^(r-1) subsets of each parity. The two possible bases mod5 are 3 and 4, ratio 3/4=2 mod5. Consequently Q_d=2^(+/-2^(r-1)) mod5: it is 2 or 3 when r=1, -1 when r=2, and 1 when r>=3. Therefore any squarefree d>1 with singleton Q_d MUST have d=qr with q,r distinct primes both 3 mod4. In particular ALL prime-index packets Q_q have at least two distinct roots. No factoring Q_d is needed for these exclusions.

For nonsquarefree d with R=qr and both q,r=3 mod4, Q_d=-1 mod5; if singleton then w even and positive, so 25|Q_d+1. Since m is coprime to20, modular evaluation of
 Q_d=(1+2^m)(1+2^(mqr))/[(1+2^(mq))(1+2^(mr))]
 uses only m mod20 in {1,3,7,9,11,13,17,19} and q,r mod20 in {3,7,11,19}. Denominators units mod25. The following is the table of numerator N=(1+2^m)(1+2^(mqr))+(1+2^(mq))(1+2^(mr)) mod25 for m=1, with rows/cols 3,7,11,19:
 20 20 20 20
 20  5 15 10
 20 15 10  0
 20 10  0  5
For the other seven m the zero positions are exactly the same (verify the modular formula for eight m, sixteen pairs; included check.py, exhaustive on residue classes, not a cutoff on d). Hence for nonsquarefree d of this radical shape singleton additionally requires {q mod20,r mod20}={11,19}. For m=1 and any other residue pair, singleton requires w=1 (v5 exactly1). For m>1 when Q_d is not -1 mod5, a singleton has w=0 and h=1. These latter pure singleton cases have NOT been excluded.

## 3. Inherited identity and pure-index packing
Use the prior selected repeated-block rational-functions construction, resolution A>=4, a positive integer t, g0=gcd(a,t), original true roots. In exact identity 3 prod f_p(v)=2^s v^t+1, each group d'|g0 has a representative true root p_(d'), and every prime in that group other than the representative divides a remaining incoherent denominator M_j-1 in its tree. The original packet Q_d maps to group d'=d/gcd(d,a/g0). Every residual denominator obeys k_j>A|delta_j|, sum |delta_j|/k_j<1/A. Here k_j is actual repeat count; delta_j is the degree defect; representative word has exponent H_j and cross charge W_j. If A>=X, or any independent sufficient condition, all remaining denominators are pure: M_j=2^H_j. Assume that condition in Sections 3-5. In particular H_j<a/A and sum k_j H_j<=H2=a-Y-2<a.

Define D={1} union {d>1:d|a,Q_d contains >=2 primes}. At least one prime from EACH demanded packet d is not the single representative of its group; for d=1 prime3 is never a nonbase representative. So assign each d in D to an incoherent pure denominator j divisible by that prime, implying 2d|H_j. Let B_j be the nonempty bins (a partition of D). Then 2 lcm(B_j)|H_j. Weighted Cauchy with the inherited harmonic budget gives
 a-Y-2 >= sum_j k_j H_j > A (sum_j sqrt(|delta_j| H_j))^2 >= 2A (sum_nonempty bins sqrt(lcm(B_j)))^2. (P)
The middle strict bound holds since a nonempty demand exists (base3). This can be strengthened by also assigning singleton indices in every group except at most one root, and by retaining tree-local restrictions; (P) is a deliberately relaxed necessary condition independent of representation complexity K'. It is also independent of the number of unselected rows, period parity and period lengths. No claim (P) sufficient for identity.

In particular, every d in D satisfies a-Y-2>2A d. For D_upper={d|a: d squarefree, d>1, not a product of two distinct 3 mod4 primes}, Section 2 proves D_upper subset D by a purely index-based test. If q|a ranges over distinct prime divisors, all q belong to D. Assign these primes to the bins above. For any nonempty bin of distinct primes q>=7, sqrt(product q)>=sum sqrt(q), by induction: for two factors x,y>=sqrt(7), xy>=x+y, and if product of previous >=sum, applying xy>=x+y yields the step. Thus (P) implies
 a-Y-2 > 2A (sum_(q|a) sqrt(q))^2. (Q)
In contrast with a bound on K', the sum has no prescribed cardinality. The inequality also holds for a=prime, where it is impossible.

## 4. Radical defect cap (pure identity branch)
Put R_a=rad(a), m_a=a/R_a. If R_a is NOT a product of two distinct primes both 3 mod4, then R_a is a demanded index by Section 2, hence
 a-Y-2>2A R_a,
 and therefore m_a>2A>=2X when A>=X. (R)
In this branch, an exact identity forces X<m_a/2 even when a is highly composite and K' arbitrarily large. This is a bound on X relative to the radical defect, NOT a universal cap. If m_a<=2A, exact identity excluded regardless of singleton primality at a. If R_a is such an exceptional pair and m_a>1, Section 2 further excludes Q_a singleton unless q,r occupy the classes 11,19 mod20. Since Q_a composite would be demanded and a-Y-2>2Aa impossible, this also excludes the exact identity.

For squarefree a>1 (m_a=1) the only exceptional case under pure incoherence is a=q r with distinct primes both 3 mod4. Even there, (Q) gives a-Y-2>2A(sqrt(q)+sqrt(r))^2, strengthening the earlier individual high-index test q,r>2A. In particular X<qr/[2(sqrt(q)+sqrt(r))^2] with A>=X. These inequalities are strict; equality excludes identity. The residue classification also forces prime Q_a in the exceptional case and its h,w as in Section 2.

## 5. Nonidentity consequence and scope
Choose A=max(4,X), T=(A max(1,K'))^K' (ungrouped approximation). Wherever (P), its index-only necessary consequences (Q),(R), or Section 2's composite-packet tests exclude identity, the previous elementary nonidentity estimate applies to arbitrary even/odd mixed selected words:
 a <= 2T[2H0+2X log2(5)+2K'+log2(3)+3T+4].
With H0=0 and fixed K'>=1 gives a=O_(K')((X+1)^(2K')). No uniform K' bound and no absolute X bound. Even in squarefree semiprime exception, q,r can grow. Nonsquarefree singleton packets with other radical shapes and m_a>2A remain; (R) is not known to force a contradiction unconditionally. The proof uses prior identity theorem and actual forest hypotheses, not generic arithmetic properties of cyclotomic primes. No Lean or official problem closure.

Sources: incoherent-period-budget-20261216, https://github.com/miracleyacchi-lab/open-math-research/tree/e4fb25b444c7b2771a46df9f77d912e2618c4a7c/Erdos1052/Reports/incoherent-period-budget-20261216 ; source-polynomial-identity-20261216, https://github.com/miracleyacchi-lab/open-math-research/tree/3db2ca586dbc110f33cc4e854b32c9d503991f60/Erdos1052/Reports/source-polynomial-identity-20261216 ; prior prime a two-root argument referenced in https://github.com/miracleyacchi-lab/open-math-research/tree/8913f88db8c8850eb11d2969cac2aef10555689d/Erdos1052/Reports/incomparable-repeat-cancellation-20261215 . Assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
