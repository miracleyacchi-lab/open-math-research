# G57 — uniform exclusion of every Gale rank in two long-axis bands

## Theorem
In the strict rectangular H3 range, put L=a+b−2, r=ceil(abc/(L+c)), E=ab−r, Q=E/L. The genuine ordinary tangent sum has full rank abc in either band
  (I) c≥28 b²/a and Q≥2;
  (II) c≥19 b²/a and Q≥3.
There is no separate lower bound on a, upper bound on b/a, parity condition, or bound on any Gale rank. This gives the official integer-grid witness in these bands. It does not prove H3 outside the bands.

## Pinned ingredients and reduction
Use X=b/a≥1, N=ab, Y=Q−1, σ=rL−cE, and at a hypothetical generic defect use m=dim J_i, H=dim Σ J_i, projection ranks n₁,n₂, Hessian rank j, and d=E−L. We use CONTACT_PLANES (genuine plane test and global contact-span bounds), FRACTIONAL_PURE_ARM in both orientations, MIXED_HESSIAN with the relaxed projection gates from LINEAR_50, and the rank-conditioned auxiliary submersion of G56 §A. In both bands c>2L, and at p=c one has s>1 (since s=p−w,c>L+w); thus D=H in the mixed test. From the pinned movement and vertical bounds,
  H≤rm/(c−L),  d−H+m+j≥(1−2L/c)Y(L−m).
For the latter, the movement/vertical inequalities imply (c−w)(H−m)≤cYm+wm, so subtract from (c−w)d using w≤L−m and Y≥1. Also m≥1, and L−m>0 since otherwise w=j=0, which makes nonzero P singular at all generic marked pairs. Fractional pure-arm estimates give
  m−n₁≤ Γ (b−1)m/L,  m−n₂≤Γ (a−1)m/L,
whenever H≤h Q m and Γ≥h/(1−2/a); the transposed estimate follows with the smaller loss 2/b, and E/(a−1)<b follows from r>b.

## 1. Auxiliary test including e=K
For any set of R generic old pairs in sizes a',b', let L'=a'+b'−2 and K be the minimum available nonzero rank at an old marked singular pair, i.e. min{k≤min(a',b')−1:k(L'−k)≥R}. If empty, submersion is immediate. For e≤K−1, G56's isotropic pair cost k already suffices: R−e>e(L'−K), from R≥(K−1)(L'−K+1)+1. For e=K, the basic rank-conditioned margin from G56 increases with k≥K, since its derivative is at least (K−2)L'+2K, and at k=K is ≥K²+K−L'. Thus e=K also works when K²+K>L'. The statement is uniform in every full-spark coefficient list, including one depending on the actual old pairs.

Let C,q₀ denote the coefficient and minimum Q from one of the two bands, so a≥Cq₀ X from Q≤a/(CX). In the pair-size a,b uses of the test with at most t≤a selected labels, and in the pair-size a−1,b−1 uses with r−1 old labels, R≥CN/(C+2)−a. Any rank≤ξa locus in either pair size has affine dimension at most
  N[1−(1−ξ)²],
because k(a+b−k) increases to min(a,b) and X≥1. The following exact constants give a strict separation:
  Band I: C=28,q₀=2,ξ=.709, R/N≥14/15−1/56 >1−(.291)²;
  Band II: C=19,q₀=3,ξ=.664, R/N≥19/21−1/57 >1−(.336)².
Thus K>ξa. Also L'≤2Xa≤2a²/(Cq₀)<ξ²a² in both rows. Consequently **every e≤ceil(ξa)** is admissible in all of these auxiliary tests. This is important at the small end of the band: we do not silently use a 1000-dimensional cutoff or discard the ceil.

## 2. A variable-size plane test
For t chosen labels choose generic M_i-planes in J_i, with 1≤M_i≤m, t+max_i M_i≤a. Let T=Σ_i M_i=H+e with e>0. Then whenever the auxiliary test at e holds in a,b with R=r−t,
  e(E−H)≤Σ_i M_i(L−M_i).
The CONTACT_PLANES proof permits these variable dimensions. For each label i separately, generic M_i-planes have the requisite projection-rank bounds and are disjoint after projection from the selected-other-factor spans. Existence of a collection of t−1 other labels in general position to a given projection follows by extending a basis in the quotient, and permutation symmetry of the ambient generic contact data then gives the condition for the prescribed other labels. This check is individual at i, notwithstanding different sizes at other selected labels. Thus the chosen lifts are independent modulo the selected radials. The e-plane of projected relations gives full-spark old coefficient columns by symmetry of the old labels, which fixes all selected labels, their dimensions, and their choices. In the incidence argument the Grassmann cost is Σ_i M_i(L−M_i) and relations have cost e(T−e)=eH; varying only the old tuples gives the surjective differential by §1. This is the same paper argument as CONTACT_PLANES, with no assertion that the axes or generic rank witnesses can be chosen independently where shared.

In particular choose e=ceil(ξa), T=H+e, t=ceil(T/m), sizes all m except the last (whose size is in [1,m]). Then Σ M_i²≥mT−m²/4, and the test becomes
  e(E−H−L+m) ≤ H(L−m)+m²/4.                  (1)
Below this can be used with t+m<a whenever m<.302a in band I or m<.348a in band II. In fact
  t+m < h a/C + ceil(ξa)/m +1 +m.
If m=1 this is <a by a≥56 in band I and a≥57 in II; for m≥2 use ceil(ξa)/m≤(ξa+1)/2, and the displayed cutoff for m. These also ensure the old-label count for §1.

## 3. Uniform constants
Finite decimals are exact rationals. In band I set h=1.083, γ=.124; in band II set h=1.122, γ=.164. Then H≤(1+ (h−1)/X)Qm≤hQm and Γ=1+γ/X satisfies the fractional-arm estimate. Indeed
  σ/(cE)<(1+2/(CX))/(q₀ L)≤ (1+2/C)/(q₀(2 C q₀−2) X).
The product (1+(h−1)/X)(1−2/(CX)) is at least one plus the last coefficient divided by X, as verified by expanding and using X≥1. This gives the bound via r/c=Q+σ/(cL). Also
  (1+γ/X)(1−2/a)≥1+[γ−(2/(Cq₀))(1+γ)]/X≥1+(h−1)/X.
In particular n₁X/m≥X[(1−γ)a−1]/L≥((1−γ)−1/(Cq₀))/2 and n₂/m≥(1−γ)/2. Thus we can use n₁>.429m/X and n₂≥.438m in I, and n₁>.409m/X and n₂≥.418m in II.

## 4. Small contacts, both bands
Write u=m/a and set u₀=.302 in I, .348 in II. In (1) the coefficient of e is positive (use the upper bound on H and Q≥q₀). Subtract the right side from the left, divide by aE, and lower-bound with e≥ξa and H≤hQua. This gives
  ξ(1−1/Q)−h u +(m/L)[h u−ξ(h−1/Q)−u/(4Q)].
This is smallest in 1/Q at 1/q₀, since the coefficient of 1/Q is −ξ+(m/L)(ξ−u/4)<0. For 0<u≤u₀ the bracket at Q=q₀ is negative (linear in u, check at u₀). Since L/a≥l₀=2−2/(Cq₀), a lower bound is
  Ψ(u)=ξ(1−1/q₀)−h u +(u/l₀)[(h−1/(4q₀))u−ξ(h−1/q₀)].
Its derivative is negative up to u₀ (evaluate upper bound at u₀). Direct rational substitution gives Ψ(.302)> .008 in I and Ψ(.348)> .023 in II. This contradicts (1). There is no bound on H independent of the actual contact data beyond the cited movement inequality.

## 5. Larger contacts, band I
For m≥.302a choose
  x=min(ceil(.36m/X),ceil(.33a)),    y=ceil(1.084 Qm/x),
  e=min(m,ceil(.709a)).
We have x≤n₁ (integer rounding using n₁>.429m/X), xy≥1.084Qm>H. If uncapped, the argument of ceil in y is at most (1.084/.36)QX≤.10754a, so y≤n₂ by the bound n₂≥.438m. If capped, it is ≤ (2·1.084/(28·.33))a<.23464a. A capped selection can be used only with .36m/X≥.33a (if equal ceilings, classify it as uncapped); then m≥(11/12)Xa, so also y≤n₂. If e=m, selection is uncapped since m≤ceil(.709a); then
  (x+y)/m ≤ .36+.10754/.302+2/(.302·56)<6/7.
Always x+y < (.33+.23464+2/56)a < (6/7)·.709a, in particular x+y≤m when e is capped. The relaxed gates x≤n₁,y≤n₂,x+y≤m therefore hold. The mixed rectangle condition (M) applies (xy>H and e≤m), and would give (6/7)eY≤x+y. Since Y≥1, this contradicts the indicated strict bounds in either case.

## 6. Larger contacts, band II
For m≥.348a choose x=ceil(.408m/X), y=ceil(2.754 QX), e=min(m,ceil(.664a)). Now xy≥(.408·2.754)Qm=1.123632Qm>H, and x≤n₁; the y argument is at most (2.754/19)a<.145a<.418m, so y≤n₂. Also
  (x+y)/m ≤.408+.145/.348+2/(.348·57)<.926<1,
  (x+y)/a ≤.816+.145+2/57<.997.
The mixed (M) gate applies and forces (15/19)eY≤x+y. Here Y≥2, so it is impossible if e=m by the first bound or if e=ceil(.664a) by the second. This concludes the all-rank exclusion in the two bands.

## Conclusion and limits
With no generic right Gale annihilator, the ordinary three-arm tangent matrix is onto. Its full abc-minor is a nonzero integer polynomial in the factor coordinates of degree at most 2abc. Iterated univariate interpolation gives coordinates in {0,...,2abc}, exactly the official H3 grid; ordinary linear algebra then gives the required u,v,w for every tensor. No Lean verification or official acceptance is claimed. Other dimensional bands and the general high-rank noncontained branch remain open.
