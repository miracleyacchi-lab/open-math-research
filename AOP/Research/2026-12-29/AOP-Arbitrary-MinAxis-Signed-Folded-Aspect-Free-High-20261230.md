# Signed folded criterion beyond the b≥a² range

30 December 2026 JST. Mathematical theorem and explicit coverage extension; audit requested, not Lean. In strict balanced format 4≤a≤b<c<(a−1)(b−1) with c>L=a+b−2, write r=floor(abc/(L+c)), E=ab−r and Q=E/L. Either of the following implies the actual r-point tangent rank r(L+c), with no requirement b≥a²:
  (I) Q≥5/4, a≥40Q+80 and b≥64(Q+1)²;
  (II) 1<Q≤5/4, a≥1000 and Q−1≥10/a.
Only the independent-PASS sign-independent FOLDED_CROSSES gate is consumed; no new contact geometry nor ceiling is assumed. Exact original blob ddf7dd0bc0b206ca2cd3a5d507b225d5e8c0bcba, ref bc1d81d8fc7d682cf829aa767a37f898dbeffad2, Friedland/Workstreams/RECT-H3/2026-12-16/half-billion-and-middle-strips/FOLDED_CROSSES.md. The signed version is AOP-Arbitrary-MinAxis-Signed-Folded-Crosses-20261230.md §§1–2, using its true pair-space hypotheses verified below.

## Criterion

Set x=E/b=QL/b≤2Q, h=ceil x, U=L/(c−L), and choose integer k≥h+1. Set n=(k−1)b−E≥0, W0=a+k−3. The original exact sufficient gates are b≥k(h+1), (a−k) floor((b−k(h+1))/h)≥n, b>2k−2, c>W0, and k>C_s,C_b, where
  C0=Q+Q(1+U)/(Q−1), C1=Q(1+U)+Q/(Q−1),
  C_s=C0 unless 2<Q<2+U, in which case C_s=max(C0,C1),
  C_b=[(b−k+1)/(b−2k+2)] [C0+(Q−1)W0/(c−W0)].
For the row gate it suffices that (a−k)[1−(k(h+1)+h)/b]≥h(n/b), by floor(v)≥v−1. Since E≥abL/(L+c), we have c/L≥a/x−1≥a/(2Q)−1. In either (I) or (II), E=QL≤2Qb<ab/2, E>L, and r>E. Strict balance gives r−1≥c because c≤ab−L−2 and abc/(L+c)−c≥2c/(L+c)>1; also r−1≤(a−1)(b−1) because E>L. Thus the real signed contact theorem has the literal physical hypotheses in both regimes.

## I. Aspect-free upper interior

Choose k=max(h+1,ceil(Q)+8). Then k≤2Q+9≤6(Q+1), h≤2Q+1, k≤a, and n/b=k−1−x≤8 (if k=h+1 it is <1). The numerator k(h+1)+h≤13(Q+1)², so its ratio to b is ≤13/64; in particular b≥k(h+1). Hence the row margin is at least
  (a−k)(51/64)−8h ≥ (38Q+71)(51/64)−8(2Q+1)>0.
As 2k≤12(Q+1)≤b/12, b>2k−2. Moreover U≤1/18, c≥aL/(3Q), W0≤5a/4, and W0/c≤15Q/(4b)≤15/1024 (using Q/(Q+1)²≤1/4). Thus c>W0 and W0/(c−W0)≤5Q/b.

The strict scalar bounds are:
  C0−Q ≤ (19/18)·5=95/18,
  C1−Q ≤ (2+1/18)/18+2 < 95/18 when it is needed,
  (Q−1)W0/(c−W0) ≤ 5/64.
The factor in C_b is ≤1+12k/(11b)≤1+72(Q+1)/(11b). The added factor therefore costs at most [72/(11·64)](Q+6)/(Q+1)≤[72/(11·64)](29/9)<.33. So C_s<Q+5.3 and C_b<Q+5.7, both <k. This yields the true rank by the original signed gate.

## II. Very high width, small but not bounded f

Choose k=floor(a/8); h≤3, hence k≥h+1 and k(h+1)+h≤a/2+3. With b≥a the row lower bound is (7a/8)(1/2−3/a)>3a/8≥h(n/b). Thus (1) and b>2k−2 hold. We have U≤1/(2a/5−2)<3/a, W0≤9a/8, c≥(2a/5−1)L≥.399a² and therefore W0/(c−W0)<4/a. Here C_s=C0 and Q/(Q−1)=1+1/(Q−1)≤1+a/10. Thus
  C0≤a/10+2.55+3/a,
  C0+(Q−1)W0/(c−W0)≤a/10+2.55+4/a.
The factor in C_b is ≤7/6 (since (k−1)/(b−2k+2)≤(a/8)/(3a/4)). Consequently C_b≤7a/60+2.98<a/8−1≤k for a≥1000, and C_s<k too. This proves the second claim. It excludes a true low-Q defect whenever f=E−L≥10L/a, even at bounded aspect.

## Corollary: an explicit wide uniform complement when b<a²

Assume a≥10^7 and a≤b<a². At 2b≤c the prior aspect-free union with S(L)=max(100,ceil(cube_root(L))+23) proves the floor whenever ab/(L+c)≥S(L) (using both signed negative and positive). If this exact continuous quotient is <S(L), then Q< S(L)+1/L, since E rounded upward costs <1. In this range L≥2a−2, so ceil(cube_root(L))+23>100. Hence
  Q+1 < (2b)^(1/3)+26 ≤ (1.3+26/215) b^(1/3)<1.421 b^(1/3),
  Q < (2a²)^(1/3)+25 < 1.3 a^(2/3)+25.
Since b^(1/3)≥215 and a^(1/3)≥215, these give b≥64(Q+1)² and a≥40Q+80. Thus all Q≥5/4 here are covered by (I). For 1<Q<5/4, (II) covers f≥10L/a; for b≥24a all 1<Q<5/4 are already covered by signed charged + physical f1, since d/b=E/b−1<1/4+5/(4·24)<.303. Use the prior all-positive-gap union for L<c<2b. Therefore in the entire domain a≥10^7,a≤b<a²,L<c<strict balance, the only remaining formats of this particular combined argument lie in b<24a and 1≤f<10L/a<250. In particular for 24a≤b<a² it covers every L<c in strict balance. The overall corollary requires the audit of the signed negative multicast theorem; the direct signed folded gates (I),(II) only require already audited contact geometry and the displayed arithmetic. This does not settle the remaining near-edge small offsets, smaller widths, ceilings, or more factors.
