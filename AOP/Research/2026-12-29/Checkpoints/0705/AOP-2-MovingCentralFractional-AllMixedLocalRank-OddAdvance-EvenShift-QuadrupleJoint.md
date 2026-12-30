# Moving central full mixed local rank: odd advance, even shift, odd m, quadruple joint packet

30 December 2026 JST. PAPER theorem, no Lean. This extends prior odd-advance/odd-shift mixed-and-all-under triple theorem to a different parity using genuine two-under QUADRUPLES. Scope exact progression and perfect exterior, not arbitrary odd t.

Take m≥3 ODD, s=2u≥2 EVEN, m1=m+s odd, m2=m1+1 even. Let t≥3 ODD, a=m+t+2. Choose positive odd L,

    Kc=m2 L (even), Ku=m1 L (odd),
    k=2m1 m2 L, p=mk+k/2+s,
    e=m1(Kc−1)=m2(Ku−1)+1, e0=k/2−s,
    h=s t (even), H=2Kc+s,
    q_B=Kc+u−2, c=q_B/4, d=h/2.

Require

    Ku≥7, Kc≥u+2,
    H≤e+1≤k, q_B positive multiple of4, d≤c+1,
    R=k−s(m1+t)>0,  s t<k/2,  k≥6s,
    C≥p, N=C−p≥3k, k divides N e0.

Also require Gstrong for audited 4-core unit-owner-remainder under-perfect packet h_U=Ku,q_U=(Ku−1)/2, at current k,e: definitions S=e+1,E_U=e+1−Ku,D1=e+1−2Ku,J4=k−2e−2, S1 by its q_U parity/J0, S2=(S−S1)/2,Mmax=max(S1,ceil((E_U−S1)/(q_U−1))),Smax=Mmax+2, and S2≥2Mmax+Smax. Other conditions from m2≥4,Ku≥7. This gate holds for large L at fixed parameters. The q_B≡0 mod4 progression is explicit, not asserted available for every m,s with L odd.

Then for every q_ext≥0 true generic mixed local rank min(akC,p(a+k+C−2)+kq_ext).

## 1. Perfect complete/underadvanced supports

Same arithmetic as prior odd-advance theorem: initial E=t(k−1)+e, pt mod k=k/2+s t by odd t and s t<k/2, F=mt+(t−1)/2. Audited common unequal schedule actual nested A_(t−1)⊂A_t yields under count m2 Ku+h, complete2m m1 Kc+s−h. Take m m1−1 PERFECT complete supports of 2Kc, q=Kc−1 probes each by actual even-K nearinteger all-q packet theorem. Take m2 PERFECT under supports of Ku, q_total=Ku+(Ku−1)/2 probes each by actual 4-core unit remainder Gstrong (h_U(e+k−1)=k times that count). All those supports exact physical independent/full. Remaining joint H=2Kc+s includes h underadvanced and H−h complete (nonnegative because d≤c+1 and H=4(2c+1)). Same original physical rank-open intersections.

## 2. Joint actual B/C and four-owner class base

In nested quotient A/A_(t−1) reduce to actual 4-core e3=A_t line, x_i in span(e1,e2,e4), outside virtual/radial rows as prior. True B residual e each H, free offdiag C only h underadvanced. Use h−1 e3 probes and one mixed e3+e4 only on underadvanced to solve C (rank k(h−1)+(k−h)) and leave h selected-only constant-B rows on underadvanced coords. Want B rank min(H e,q_B k+h).

Now H=2q_B+4=4(2c+1). Partition into quadruples, d mixed classes each TWO underadvanced + TWO complete, other pure complete (possible d≤c+1). Choose repeated g per class, distinct between, t_i distinct. q=q_B pure e2 probes, true shared U. For each selected coordinate l, pure selected q rows plus ONE same-g virtual Cauchy row kill complement H−4=2q (generic common U square rank). Within residual class other three variables remain; if l underadvanced, extra mixed constant row kills the opposite single underadvanced mate because support only on underadvanced, leaving two complete mates. If l complete no extra. Unselected coefficient l assigned a class uses two virtual Cauchy nodes to kill complement, leaves all4. Base actual row independence as earlier (selected q+1 on under, q others, virtual q each), U,u0 rank opens. B residual exact:
- pure class owner selected count3 +MΓ unselected, all4 owners.
- mixed class two under owners have selected count2 +MΓ; two complete have count3+MΓ.
All literal coordinate variables; no coupled same-class extra constraint left.

## 3. Exact mixed/full class activation and singleton packing

Balance min demands tΓ=MΓ+2 mixed, MΓ+3 pure (first fill lower baseline if possible, then cyclic; min≥2). Total Ltot=Σ tΓ. Full activation virtual row uses c=q/4 distinct classes, same true coefficient construction: disjoint class coordinate pools, U on 4c=q owner columns full rank, Loewner scalars nonzero, one independent scalar eq per active owner with generic actual coefficient arrays. After tΓ such activations, pure class killed; mixed two under killed and two complete owners each ONE residual scalar line.

Let rem=Ltot mod c, Ffull=floor(Ltot/c). Reserve rem PURE distinct classes for a final partial activation row (possible pure count2c+1−d≥c). Reduce their prior degree by1. Remaining class repetition counts sum cFfull, max≤min(tΓ)+1≤2min≤Ffull since #classes2c+1. Schedule by concatenated class occurrences modulo Ffull (each no repetition and row size c). Thus all mixed classes completed before final partial. Full rows each rank q. If rem>0, final partial activates its pure classes (4 rem owner single residual variables) and uses spare q−4rem output slots on as many already completed mixed singleton lines as fit (distinct owner labels, even if two from same mixed class, their scalar coefficient evaluations may both be nonzero on same actual a_j by generic finite opens). Their class pools disjoint from active pure classes; all resulting active owner columns distinct, ≤q, full-spark U gives exact independent scalar equations. Remaining mixed singleton lines then group q owners in virtual rows, last partial saturation. If rem=0 immediately batch all 2d singleton owners. Their residual scalar lines depend each only on their own owner, and a virtual class coefficient vector can choose nonzero evaluation on both lines if both selected in same batch; if other line intended later but same class coordinates, it might also contribute unwanted variable. This requires a refinement: ensure both complete-owner singleton lines from each mixed class are paired in the SAME remaining batch, including possible partial-fill, so no unselected singleton of that class pollutes row. Since q divisible4 even, spare q−4rem even; take entire mixed classes (2 scalar owners) up to capacity. Number remaining singleton bundles d, each size2; group q/2 classes per full later row, last partial. Therefore each actual virtual row includes both of each active mixed class scalar lines, exact true rank and no pollution.

Thus every row independent q until last saturation, B rank min(H e,q_B k+h), true rank-open Q restore. Because H e=(Kc−1+u)k−s m1, H e−q_B k−h=R>0 and <k (strict positive s), lower total k(q_B+h) independent.

Upper q_B+1=Kc−1+u pure B probes: partition 2Kc perfect B support (Kc−1 probes) plus s remainder (u probes full, u≤Kc−1, even-K all-h own theorem). Common reduced B rank opens, earlier C solve zero. Gives joint full at q_B+h+1.

## 4. Perfect exterior and true all-q

Combine perfect complete/under supports and joint: own lower (m m1−1)(Kc−1)+m2(Ku+q_U)+q_B+h independent, upper +1, remainder R as computed. Exterior central theorem applies a−m=t+2≥4,N≥3k,e0/k central; w=t+1 per-unowned base annihilator and perfect N e0/k true rank. All common actual physical opens and disjoint supports. q_base=(k−1)F+N(t+1); sum own+ext gives exact adjacent critical external counts, lower independent upper full; subset/add implies all q_ext expected.

Uniform middle split k|b gives global rank at r=(b/k)p, unbounded denominator. Specific progression m odd/s even/L odd/q_B divisible4 and gates only; no arbitrary parity/nonperfect/global completion.
