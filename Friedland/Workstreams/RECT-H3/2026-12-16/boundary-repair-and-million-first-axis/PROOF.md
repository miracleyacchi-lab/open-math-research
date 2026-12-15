# G73 — repair sparse cyclic integer transportation at the interval boundary

**M**, relative to the actual normalized packet theorem of all-large-first-axes/SECTOR.md §§1–3 at pinned main 7cf0b1689f05d9e00a0511a83a28f8f9dc7c6ba0. For strict rectangular H3, let t=c-(a+b-2). If a>=200000, t>=100, b>=1000(a+t), then the literal critical tangent matrix has full rank and the official integer witness. This sharpens the b>=2500(a+t) version of the same argument and the original b>=100000(a+t) sector. The small t<100 case is not claimed under this weaker width condition; use the earlier separate sector when its hypotheses hold.

## 1. New boundary repair lemma (integer, not fractional)

Partition an integer circle into consecutive donor intervals I_i and target intervals J_g, all lengths at least 4p for a positive integer p. Assume at least three intervals of each kind and no interval pair has total length as large as the circle (so intersections cannot occur twice around it). Initial allocation A_ig=|I_i intersect J_g| is integral and has exact prescribed row/column margins. Let an allowed edge include every pair at circular interval distance at most p (or any larger specified radius). Then there is a nonnegative integer allocation with identical margins, supported on allowed edges, with every positive entry >=p.

For each *original* tiny cell 0<x=A_ig<p, the overlap is neither an entire donor nor an entire target. It is the segment between one donor boundary and a nearby target boundary. At this donor boundary let left and right donors be I and I', and let J be the target straddling it. Suppose the tiny cell is on the left, A_(I,J)=x. Take J^- immediately preceding J. Then A_(I,J^-)>=min(|I|-x,|J^-|)>=3p, and A_(I',J)>=min(|I'|,|J|-x)>=3p. Initially A_(I',J^-)=0. Perform the 2x2 exchange
  A_(I,J) += p; A_(I',J^-) += p;
  A_(I,J^-) -= p; A_(I',J) -= p.
It preserves both margins. For a tiny right cell use the symmetric exchange with the following target. The newly positive cross edge has interval distance x<p. No donor boundary has tiny cells on both sides: both adjacent donors and the straddling target have length >=4p. Each original tiny cell is uniquely associated to a donor boundary. Thus each donor participates in at most two exchanges (its two boundaries). An original cell designated for subtraction started at >=3p, is subtracted from at most twice and remains >=p. Original tiny cells only gain; originally zero cells only gain or stay zero. Apply all exchanges simultaneously. The resulting integral allocation proves the claim. The statement does not require the initial overlap edges to exhaust all allowed edges. This avoids a degree-dependent lower-bound Hall argument.

## 2. Genuine cycle data and class counts

Retain SECTOR §§1–4: m=floor(R/a), D=2m-b, h=R-am, M_i=m+u_i, K_i=b-M_i, full destination i+1, d_i=D+u_i+u_(i+1), ell_g=t-D+a-2-u_g-u_(g-1). Use the repeated zero-sum 12-list (-1,-1,0,0,1,1,2,2,-1,-1,-1,-1), floor(a/24) copies, remaining entries 0,1,2 to sum h. The classes j=-2,...,4 each have >=a/25 donors as in SECTOR. We have m>=b/2-1>=499(a+t); D<=t/2 and D>bt/(2L+t)-2>=t/2.002-2>32. Hence M_i>=K_g, 1<=d_i<=K_g-2, ell_g>=d_i+2 and ell_g<=a+t (the maximum adjacent sum is 4; minimum is -2). The exact budget identity is
  sum M_i d_i - sum [K_g ell_g-(R-M_g-M_(g-1))]=sigma
with sigma=RL-c(ab-R) in [0,L+c). Add sigma to one raw demand, calling the resulting demands X_g.

The SECTOR estimates (D-6)m<=X_g<=(D+12)m still hold: in its mean-demand formula |Delta_i|<=2, 0<tau<=a+t+2, |kappa-1-Delta_g|<=m+4, 0<=mu delta-Dm<=2m+D+2<2.01m, sigma<=5m. The separate terms are bounded by .01m (linear Delta), 4m+16 (quadratic Delta), 5m/a (mean slack), 5m (added target slack); m>=499(a+t), a>=200000. These prove the displayed estimates directly.

For N_j=sum M_i over donors of class j, total T=sum X_g and q*_(j,g)=N_j X_g/T, the fractional counts satisfy
  q*_(j,g) >= (m-1)/(m+2) * (D-6)/(D+4) * m/25 >= m/35,
  q*_(j,g) <= (m+2)/(m-1) * (D+12)/(D-2) * m <1.8m.
Use D>=32 and m>=499(a+t). Correct integrality by the existing SECTOR §5 consecutive-class scheme (round j not 0,1 by floors/ceilings preserving sums, then use mod D correction on 1 and solve 0). For the two corrected rows the change is at most D+8; all others at most one. Since D+8<=t/2+8<=m/900, the final integer class counts obey
  m/40 <= q_(j,g) <=2m.
They have exactly the desired class and weighted target margins. These bounds, rather than the previous m/100 lower bound, yield the stronger threshold.

## 3. Sparse realization without forbidden receivers

For each class, put consecutive target intervals of lengths q_(j,g) around the circle of circumference N_j. Place the donors by the provisional equal-spaced-start assignment of SECTOR §6: reject a starting point within distance 4m of either forbidden target (own and full receiver). At most 50 points are rejected per donor and at most 2404 donors per point (the weaker q>=m/100 suffices). Since n>=a/25>=8000, Hall provides a matching. Replace the provisional starts by actual consecutive donor intervals of their ordered lengths M_i in [m-1,m+2]; drift at most 3n<=3a<m. Consequently every forbidden target is farther than m from its donor interval. All allowed edges with distance <=m avoid forbidden pairs. This uses only the matching part of §6, not its lower-bound transportation argument.

Let p=floor(m/160). Each donor and target interval length is >=4p; there are many intervals, and each length <=2m while the circumference >=8000(m-1), so the no-double-intersection condition of the lemma is satisfied. All edges introduced by the lemma have distance <p<=m; the initial overlaps also avoid the forbidden targets. Thus divide the class counts among actual owners with every positive p_ig>=p>=3(a+t)>=3ell_g. Combining all classes retains the exact weighted budgets X_g, and all rows retain M_i labels. Apply the genuine clustered packet theorem (SECTOR §§1–3), with its actual shared-factor lifts and common nonempty rank opens. The full integer minor of degree <=2abc yields a point on the official grid by coordinatewise interpolation.

The boundary lemma was also tested on 2000 small random integer partitions as a diagnostic, not a premise of the proof. No finite tangent rank checks or unrestricted H3 claim.
