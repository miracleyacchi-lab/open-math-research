# Positive pooled mixed moment boundary: balanced-run uniform slack without C-dependent group rounding

30 December 2026. Exact arithmetic sufficient addendum to AOP-HalfPositive-PooledMixedMomentBoundary-ActualGlobalPairBundleCapacity.md; this consumes its new true physical rank only if independently accepted. Scope same even group e=2m, true H targets, all parent low/map gates, q=floor(H/e)>=2, r=H-eq, b=e-r, B=E-C(q+1), Z=floor(C/R). Define group slack Delta_g=eE-H(C+F). No numerical B_a.

Take L_i^lit=floor/ceil(s0 H/m), total s0H (s0=n+1), so each at least 4s0 from H>=2e. Choose their actual consecutive label runs as parent. Each sees at most two split targets, a_i,b_i in [0,s0-1] hence L_i'=L_i-a_i-b_i>=2s0. For m=1 use no bridge, t_i=0. Set
  Jbr=s0-1 if m>=2, else 0,
  Lmax=ceil(s0 H/m),  Mbridge=min((m-1)s0(A-1),4s0(A-1)).
Sufficient bulk conditions are
   B>=Mbridge,     B>=(n-1)Lmax + R Jbr.
Then parent all reserve palettes and U_i>=0 hold. These are *actual* exact integer B values, no asymptotic substitution.

The parent's boundary demand d_i=max(0,L_i'-2floor(U_i/R)) satisfies the exact identity
   R*d_i=max(0,P L_i + R |a_i-b_i| - 2B +2(U_i mod R)).
Indeed U_i=B-(n-1)L_i-R max(a_i,b_i), and R L_i' +2(n-1)L_i+2R max = P L_i + R|a_i-b_i|. Thus each d_i is bounded by
  R*d_i <= max(0, W-2B),  W=P Lmax +R Jbr+2(R-1).
(Note U_i>=0 is already required.) If
   m W <= 2m B + R Z b,                                              (2)
then every d_i<= Z b/m (real bound). Consequently sum_i d_i<= Z b; and b/m<=2 and b/m<=b, hence d_i<=Z min(2,b). Exactly both integral Hall gates of the physical parent. No claim all boundary capacities necessarily fully used.

Using eB+C b=eE-C H and e=2m, inequality (2) is equivalent to
   Delta_g >= P(m Lmax-s0 H) + m[R Jbr+2(R-1)] + b(C mod R).         (3)
The first term is at most P(m-1); in particular for R=1 the sufficient uniform slack
   Delta_g >= P(m-1)+m(s0-1)                                       (4)
(m>=2; m1 zero) has NO C+F group rounding term and no loss per integer moment-target allocation. This is the substantive improvement over independent balanced moment counts. For R>1 retain actual modulo and floor terms; an optional uniform RHS b(Cmod)<=e(R-1). The bulk conditions above can still be the actual bottleneck, especially when q is small; this does not remove them.

For single all-extra even group e0, use H=h directly (no floor of H capacity). If e0 odd, one singleton may use earlier exact unbalanced singleton capacity H_s=floor(E/(C+F))>=2; attach only for low routing, pooled even group e=e0-1 with H=h-H_s, require all same group gates. Its true Delta_g=Delta-(E-H_s(C+F)), remainder in [0,C+F-1]. On common true high-data abstract product, choose separate rank witnesses for even group and singleton and intersect their nonzero opens, same earlier unbalanced singleton proof; all-high physical dominance or exact selected-data total attached labels gate retained. No assertion all H necessarily permit this exact split; it is a sufficient option only.

No global cutoff, no extra tensor rank computation, no claim beyond the actual pooled moment boundary source's scope.