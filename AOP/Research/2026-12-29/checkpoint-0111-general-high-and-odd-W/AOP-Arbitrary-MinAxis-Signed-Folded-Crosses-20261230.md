# Signed folded-crosses transfer at arbitrary minimum axis

30 December 2026 JST. Mathematical result, secondary audit requested, no Lean and no finite seed. In strict balanced long-third a≤b<c<(a−1)(b−1), c>L=a+b−2, put r=floor(abc/(L+c)), E=ab−r, Q=E/L. For every a≥26, b≥a², 5/4≤Q≤a/4, the true r-point affine tangent rank is r(L+c). More generally the individual geometric and scalar conditions (1),(3) of the original folded theorem are sufficient at the true floor, provided c>L, E>L, E<ab/2 and the strictly balanced contact hypotheses used below. The original source is [FOLDED_CROSSES §§1–5](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/half-billion-and-middle-strips/FOLDED_CROSSES.md), blob ddf7dd0bc0b206ca2cd3a5d507b225d5e8c0bcba; the exact flag input is [EXACT_CONTACT_FLAG](https://github.com/miracleyacchi-lab/open-math-research/blob/c4d230998d81df0fa3472ba8ca5e3970793d72d1/Friedland/Workstreams/RECT-H3/2026-12-16/exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md), blob cd85189845edc5f8a67c612550f9f374bdf5e4c3. The original source's separate Q<5/4 argument and archived high-ratio bound are not invoked for this proof.

## 1. The folded joint-domain theorem is sign-independent

Let h=ceil(E/b), choose an integer h+1≤k≤a, define n=(k−1)b−E, and require
  b≥k(h+1),   (a−k) floor((b−k(h+1))/h)≥n.                           (1)
FOLDED_CROSSES §§1–3 constructs a quotient by r=ab−E independent actual pure products. The dimensions of its local kernel layers, preserved first k row arms, and exact mandatory cross cells depend on a,b,E,r but not on c or the sign of σ=rL−cE. For E>L and E<ab/2 the projected pair tangents have dimension L, r−1≤(a−1)(b−1), and r>E. Strict balance and c>L imply r−1≥c at the true floor, since abc/(L+c)−c=c(ab−L−c)/(L+c)>1 as ab−L−c≥2. These verify the actual contact selection hypotheses. Hence the first and second true joint-domain incidence estimates (2) of the source are available with the same k and n at this r. We use the whole crossed domain, never substitute independent full tangent planes for it.

## 2. Exact σ terms in the contact argument

Under a genuine floor defect, ν+σ≥1, where ν is actual generic affine corank. Let w,H,g,m,j,p_Z be FOLDED_CROSSES §4 contact notation, in particular w>0, m>0, w+m+j=L, p_Z=E−H=w+g, and D=c−L>0. If w=0 the nonzero support would be killed by all separated first factors, which span A; m>0 follows from the exact contact identity with ν+σ>0. The generic smooth-lift, full-support refinement and stacked true contact dimension estimates in its §4 are independent of the sign once the literal terms are retained. In particular its exact identity and lower bound gH+wm give
  (c−w)H≤(r−w)m−ν−σ,
  (c−w)g≥(r−E−D)w+(r−w)j+ν
          =(Q−1)D w+(r−w)j+ν+σw/L
          >(Q−1)D w.                                                (4)
Here ν+σw/L≥ν+σ≥1. Thus ordinary §4 comparisons hold; for example writing x=c−w and using r≤cQ and ν+σ>0 gives
  Hp_Z/(m g) ≤ (1+(Q−1)c/x)(1+x/((Q−1)D)) = B(x).
All large-contact scalar estimates are exactly the ones in §4.

It remains to check that the strict small-contact improvement used for Q≥2+U (U=L/D) does not lose its sign. Put K=ceil(E/(b−1)); (1), n≥0 and k≤b imply K≤k. If u≤b−k is the small-domain parameter from (2), then m≤u≤b−k≤(b−1)−K+2, so the original exact small-set independence lemma has no projection loss. That lemma's §§1–2 use the actual radial lift and constituent velocity ranks, not the slack sign; §3 gives exact inequalities
  (D+j)(H−Qm)≤wm−Qjm−ν−σ(1−m/L),
  (D+j)p_Z≥(r−E−m)w+rj+ν.
Because ν+σ(1−m/L)≥ν+σ≥1, the first yields H/m≤Q+w/D. In the second write r−E=QD+σ/L. Subtracting (D+j)(Q−m/D)w from its right side gives
  j(r−Qw+mw/D)+ν+σw/L>0,
since r>E=QL≥Qw. Thus p_Z/w≥Q−m/D≥Q−U+w/D. This is precisely the sharper rational estimate used by §4, with no ceiling inequality silently retained. Therefore its contradiction applies under the same C_s,C_b when k>C_s and k>C_b.

## 3. Reuse of exact uniform arithmetic

At this true floor, E=ceil(abL/(L+c)), so U=L/(c−L)≤(E/b)/(a−2E/b), which is no larger than the bound in the archived arithmetic of FOLDED_CROSSES §5 using χ=E/b+1/b. Also h is exactly ceil(E/b), and E/b=Q(1+(a−2)/b) as there. The source's interval table in §5.2 therefore applies verbatim over 5/4≤Q≤7; the highest row uses a≥27, implied by a≥4Q when Q≥6.75. Those constants simultaneously bound the true Folded-condition row margin and C_s,C_b; the original rows compare the appropriate integer k strictly against their last two constants. For Q≥7 use k=ceil(Q)+2 as in §5.3; all its inequalities only use a≥4Q, b≥a², E/b≥Q, h≤Q+1.25, and U≤.54 (so c>2.85b), each true at this floor. These source arithmetic arguments are seed-free rational inequalities, not a loop over formats or a ceiling theorem used for floors. Combined with §2, they exclude every actual floor defect in the stated region.

For Q<5/4 at a≥26,b≥a², the separate signed upper theorem AOP-Arbitrary-MinAxis-Signed-Charged-High-Floor-b24a-20261230.md and individual physical theorem AOP-Arbitrary-MinAxis-Physical-High-End-f1-20261230.md supply the missing high end once those notes are independently audited. In fact b≥24a, d/b<(5/4)(1+1/a)−1<.30, so 2d≤b+n−2, and strict balance ensures f≥1. This is a separate application, not a new assertion of the original folded construction below Q=5/4.
