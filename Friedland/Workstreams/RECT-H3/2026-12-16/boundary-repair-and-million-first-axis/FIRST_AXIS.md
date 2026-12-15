# G74 — effective first-axis cutoff 10^6

**M (relative to the pinned geometric inequalities).** Every strict rectangular H3 format with a>=10^6 has full literal critical tangent rank and official integer-grid witness. This is a quantitative refinement of effective-finite-box/EFFECTIVE_FIRST.md at pinned main 7cf0b1689f05d9e00a0511a83a28f8f9dc7c6ba0. All geometric identities, Schubert tests, actual plane selections and code arguments have the same premises as in that paper. We give the modified finite gates and constants; no claim of an independent audit of all underlying geometry. New sparse sector G73 is used only for high-ratio near-diagonal formats.

## 1. Reduction
Keep notation A=a-1, B=b-1, L=A+B, N=ab, r=R, E=N-r, Q=E/L, d=E-L, D=c-L, X=b/a, and genuine contact dimensions H,p_Z,g,w,m,M,z with the meanings in EFFECTIVE_FIRST. By pinned short/diagonal/small-normal closures take c>L,d>=10. QUADRATIC_ASPECT gives X>37 because 700*37^2<10^6 and 3120*37<10^6. Thus L/b,L/B<1.028. Also r>N/2 and 1<Q<a/2. The actual contact inequality and realizable Schubert test of EFFECTIVE_FIRST §1 are unchanged.

Below, for Q>=750, WIDE_FREE gives the useful implication
  L>(s-22)s(s-1)>.96 Q^3
in any surviving negative canonical layer with index s>=floor Q. Indeed positive/equality layers are closed and (s-22)s(s-1)>=(Q-23)(Q-1)(Q-2)>=Q^3(1-26/Q)>.96Q^3. For Q>20000 the stronger .99 Q^3 follows the same way. Thus X>.96 Q^3/a-1, with .99 in the high range.

## 2. Low and intermediate ratio Q<=a/50

Since (E+1)/N<.020561, c/L>47. Consequently the same contact subtraction as EFFECTIVE_FIRST gives H<=1.022 Qm and p_Z>=.978 Qw. In particular g/p_Z>=1-1/(.978Q), and alpha=1-L/c>.978. We split the available actual graph tests more finely.

### 2a. Q<=.75 sqrt(a)

For 1<Q<1.05, the proper support identities (3) of EFFECTIVE_FIRST hold, in particular H-m<ym/alpha, g/p_Z>y alpha/(1+y alpha) for y=d/L. The Kronecker batches there give ky>2.42 from (a-6)B*d/[4L(A+d)], d>=10 and L/B<1.028. Thus m>2a implies M/m>1/2 and violates ky(M/m)alpha <= (1+y/alpha)(1+y alpha)<1.11.

For 1.05<=Q<1.5, k=400 generic graph tests are allowed (row cost <=2*401, k<r). If m>2a, then g/p_Z>.026 and k(M/m)(g/p_Z)>5.2>1.022Q, contradiction.

For 1.5<=Q<=20 use k=10000, row cost <=21*10001<a. Here g/p_Z>.318; if m>1.1a then M/m>1/11, giving the same contradiction. Thus m<=1.1a on this range.

For 20<Q<=.75 sqrt(a), take k=ceil(1.6Q+2). Row cost <=(1.028Q+1)(1.6Q+4)<=.9252a+4.284sqrt(a)+4<a. If m>4a then M/m>.75 and g/p_Z>.948, contradicting the Schubert bound since 1.6*.75*.948>1.022. Therefore m<=4a.

Obtain old coefficient tuples as in EFFECTIVE_FIRST §2.3. In 1.5<=Q<=20 select a labels, scalar nullity e_0=4m<=4.4a. For Q>20 in this branch use e_0=ceil(1.12m)<=4.48a+1<4.5a. The strict test e_0 g>Hw follows respectively from 4(.978Q-1)>1.022Q and 1.12(.978Q-1)>1.022Q. H+e_0<=a(m+j), and evenly spread local selection sizes <=ceil((H+e_0)/a) are <b-a (H<=1.022*.75sqrt(a)*4a, e_0<=4.5a). These satisfy the same actual plane selection and moving radial hypotheses, so R_0>=r-a and e<=e_0.

For Q<1.5 use the actual long selection of EFFECTIVE_FIRST and LONG_RADIAL instead. In this range c/L>600000 by E/N<1.542/a, hence 1/alpha<1.000002. We already have m<=2a. If u=H-m=0, the common tangent exclusion applies (r>5L+11); otherwise g=d-u+j>.9459d since u<1.000002 dm/L and X>37. The selected count
  t_*=floor((u+1)p/g)+1 <=2(1.000002)(1.5)m/.9459+1 <6.4a
satisfies 2t_*<b, r>3t_*, r-t_*>=b. Nonzero first contact projection from STATIONARY_FOURIER as in the pinned proof supplies genuine independence and a nonzero old tuple, with e<=t_* and R_0>=r-t_*.

In all cases here e<=6.4a, q_old<=e+a<=7.4a, N-R_0+a<=E+14a<.000772N. The scalar rank-stratum exclusion of EFFECTIVE_FIRST thus gives k'>.99a, M_old=sum min(i-1,k')>.49a^2. The left side of LONG_RADIAL (3) is >.49(1-14.8/37)a^2b=.294a^2b. Its right side is <=[.000772*7.4+6.4^2/(4*37)]a^2b<.283a^2b. Contradiction.

### 2b. .75 sqrt(a)<Q<=a/50

Here Q>=750, and the canonical negative-layer width implication gives X>.96*(.75)^3 sqrt(a)-1>=404. Hence L/B<1.003. Use MATCHED_GRAPHS §1 as in the pinned middle-ratio case, row cost <=2.5(1.003)Q+68<a. If m>16a then M/m>15/16; for M<=B/2, H>=1.1(Q-4)M>1.022Qm since 1.1(1-4/750)(15/16)=1.02575. For M>B/2 its codimension bound p_Z<= (.9q+.2)w<.978Qw gives the other contradiction. Thus m<=16a.

Select a labels with scalar nullity e_0=ceil(1.1m)<=17.601a. The same plane selection hypotheses hold: e_0g>Hw since 1.1(.978Q-1)>1.022Q, H+e_0<=a(m+j), and the local size is <=.32704a+19<b-a. Thus e<=17.601a, q_old<=18.601a and R_0>=r-a. Here k'>.97a, since the rank<=.97a stratum has codimension >=.03a(b-.97a)>.029N while N-R_0+a<=E+2a<.02057N. Again M_old>.49a^2.

* If Q<=a/100, N-R_0+a<.01029N. LONG_RADIAL left side >.49(1-2*18.601/404)a^2b>.444a^2b; right side <=[.01029*18.601+17.601^2/(4*404)]a^2b<.384a^2b.
* If Q>a/100, WIDE_FREE gives X>.96a^2/100^3-1>959000. Left side >.489a^2b, right side <=[.02057*18.601+17.601^2/(4*959000)]a^2b<.383a^2b.

This covers the entire ratio interval without a gap (a>=10^6 ensures 20<.75sqrt(a)<a/100<a/50).

## 3. High ratio Q>a/50

Then Q>20000 and WIDE_FREE gives X>.99a^2/50^3-1>7.9*10^6; hence L/B<1.000001. First exclude D<50a or QD<350L. For D<100, use the original all-gap near-diagonal sector b>=100000(a+D) and a>=200000, automatic here. For D>=100 and D<50a, G73 applies since b>=1000(a+D). If QD<350L then D/L<17500/a<=.0175, and the exact floor formula gives Q>.495a (using b/L>1/1.000001). Thus D<708L/a and
  1000(a+D)/b <1000/(7.9*10^6)+708000(1.000001)/a<1.
So again G73 applies. The remaining genuine contact branch has exactly (5) of EFFECTIVE_FIRST: D>=50a, QD>=350L.

Its exact contact bounds H<=1.023Qm, p_Z>=.977Qw remain unchanged. The ADDITIVE_BAND layout with n_*=floor(q/4) paired blocks costs q+3n_*+51<=1.75(1.000001)a/2+51<a. For m>50a its H or p_Z inequalities contradict these bounds as before, using Q>20000 instead of 100000 (1.05Q-3.25 times .98 is >1.023Q; (.95q+.2)<.977Q). Thus m<=50a.

Use the genuine full-spark outside code construction of EFFECTIVE_FIRST §3.3: rho=12m<=600a, H+rho<=a(m+j), local size<=26a+601<b-a. The normalized tested product rank is at most
  1.023/12+1/Q+1.023m/L<.086
because Q>20000 and X>7.9*10^6. In the isotropic column degeneration q_l>=a/50-1, q_l<=a. The same discarded-index bound is
  a+d_l+d_l rho/(q_l/2-1)< .73*10^6 a^2
since d_l<=q_l rho and q_l/(q_l/2-1)<2.001. This is <.2N_0 where N_0=r-a>.49ab>3.871*10^6 a^2. The full-spark trace on large components retains at least .8rho. Their first projection dimension h>=q_l/2>=a/101, hence
  binom(h+3,3)>=h^3/6>=a^3/(6*101^3)>600a>=rho
for a>=10^6. The degree-three lex shadow estimate of the pinned proof yields factor >=q_l/8. Thus each column contributes at least .8rho*q_l/8 and, summing over columns, the normalized product rank is >=.1, contradiction.

This exhausts the domain at a>=10^6. Every comparison uses actual rank/incidence statements at finite parameters, not an asymptotic limit or numeric tangent test.

## 4. New finite box
With G72 at a>=9, and previous outer-width theorem at 5<=a<=8, any possible exception now has
  5<=a<10^6, L<c<(a-1)(b-1),
  b<(100a)^12 for a<=8; b<(100a)^6 for a>=9.
In particular b<10^48 (800^12<10^36). Other proved regions still remove candidates within the box. This remains a finite but very large unresolved region. No full H3 or Lean/official acceptance claim.