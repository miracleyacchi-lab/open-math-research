# Five-axis j3 half-balance cross proof V2 (arbitrary relative isotropic; no mutual-case split)

Status: proposed shorter replacement for cross-spectrum part of FiveAxisJ3-HalfBalance-MutualCross, independent audit required. It uses new RelativeIsotropic-ArbitrarySection lemma (separate audit). Same c5,j3 actual sparse B/known partial Q dominance and radial proof; no new scope. Initial mutual-cross source retained with its named corank corrigendum. This V2 is intended to remove unnecessary rank-case complexity once audited.

At L>=2500,h<=L/10, .6L<=r<=.6016L,k=L-r>=.3984L. Actual single gauge excluding source l valid, own coefficients nonzero fibre argument unchanged. All-own-zero ell=6, choose offdiag nonzero directed block A_il rank>=r, diagonal source A_ll=0. Select r independent coordinate input columns, image E' arbitrary r-plane (may correlate with actual jets). Known actual k partial rows in other map A_li (image E_l) give its aux <=(r-k)L+1; selected A_il columns Lr, total A/L²<.804801. Condition genuine Q_l and known rows/sections, Q_i general uniformly all those operators. Scalar rank<=s implies cross rank<=floor(s/2). Let a=r-floor(s/2). Ordinary mixed cost C_h(a)>=a(L-r-h)+a²/2. By RelativeIsotropic-ArbitrarySection, **for ANY fixed selected image E'** (not generic), if r>=2a+2h the cost instead C_0(a)>=a(L-r)+a²/2. In particular for every 4<=a<=8, r−2h>=.4L>=1000>16. The new estimate is uniform fixed operators; no correlation assumption.

Low s0=r+20, a/L>=.296, L-r-h>=.2984L. N=7 independent scalar lambda tests ordinary cost >=7(.296*.2984+.5*.296²)L²>.9249L², subtract Nr<=.001685L², strict >aux .804801. Thus low span<=ell.

Intermediate s0<s<=2r-ell-2, a in [4,r/2]. Generic projective test-subspace lemma m=r-2a+ell+1, N=m+1=r-2a+8, lambda per test dim 2a-8. For a∈[4,8] use no-h relative C_0:
g_0(a)=(r-2a+8)[a(L-r)+a²/2-(2a-8)].
Concave since r<=.6016L, L-r>=.3984L, g0''<0. At D4,N=r,testdim0, normalized g0>=.6*4*.3984=.95616. At a8,N=r-8,testdim8, g0/L²>=(.6-8/2500)*8*.3984>1.902. Both strict >aux.

For a∈[8,r/2] use ordinary h-loss:
g_h(a)=(r-2a+8)[a(L-r-h)+a²/2-(2a-8)].
Concave since L-r-h>=.2984L, g''<.6016L+16-1.1936L<0. At a8 normalized >=(.6-8/2500)*8*.2984>1.424. At r/2,N8, normalized >=8(.3*.2984+.045-.6016/2500)>1.074. Both strict. Thus g>A throughout intermediate, projective rank strata dim<=r-2a+ell<=s-r+ell. High rank >=2r-ell-1 trivial. Remove low span ell and usual scalar-gradient incidence yields all affine fibres codim>=r-ell, excludes actual all-ownzero relation dimension<=r-ell-R-1. Shared-only BR unchanged. No rank(A_il) or reciprocal-edge case split, no full-matrix aux issue.

Actual radial as corrected original source: isotropic a0=2c=10 gives corank<=L/10+5, K projection>=.3L-9.5 gap>=.2L-14.5>N15, true N-conormal cubic H3>=.7L³/6 ->cost1.75L³ > same full aux. Upper shared Hall, exact analytic row projection, lower gamma addition remain dependent on true smaller-axis one-extra/dense half base. Thus same result at practical c5,j3 half balance with simpler uniform small-corank proof, conditional on new lemma and prior dependencies. No new claim outside that scope.
