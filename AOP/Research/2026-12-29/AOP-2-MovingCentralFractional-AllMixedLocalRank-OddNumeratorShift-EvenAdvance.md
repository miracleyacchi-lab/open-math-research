# Full moving-central mixed local family: arbitrary odd numerator shift and even complete-advance count

30 December 2026 JST. PAPER theorem, no Lean. Extends audited s=1 moving density full local all-q theorem and even complete-advance addendum. Here s is a positive odd integer SHIFT of the own count (not the advance remainder).

Take

    m≥2, s=2u+1≥1, m1=m+s,
    t≥2 EVEN, a=m+t+2,
    K≥5, K≡1 (mod4), K≥s+2,
    k=2m1 K, p=mk+k/2+s,
    e=m1(K−1), e0=k/2−s,
    h_bad=s t, H=K+s,
    qstar=(K−1)/2, q_B=qstar+u,
    J=(2m+1)m1, p=J K+s.

Assume

    h_bad≤H,
    k/2 > s(m1+t),
    k≥6s, C≥p, N=C−p≥3k, k divides N e0.

If q_B is ODD, additionally require

    E0=e+1−H≥0,
    T_pair=E0+(H−h_bad)/2 ≥ 2 q_B.                 (odd gate)

For q_B even no last gate needed (E0≥0 already follows main size bounds below). These are explicit sufficient conditions. For fixed m,s,t and large K in stated progression they hold (including odd gate) and choose N multiple k if desired. Then for every q_ext≥0 the true generic mixed local rank in a×k×C with p own full tangents and q_ext additional simple AC radials times middle is exactly min(a k C,p(a+k+C−2)+k q_ext). This gives unbounded central fractional slopes m+1/2+s/k; no arbitrary s parity, arbitrary t, nonperfect exterior or global all-rank claim.

## 1. Exact initial dimensions and common unequal advance schedule

Write ρ=k/2+s. Then initial own conormal per col E=(a−1)(k−1)−(p−1)=t(k−1)+e; 0<e<k−1, so complete advance count is t. Since t even and s t<k by gate, p t mod k=s t=h_bad. Full events F=m t+t/2 (each k−1 true probes, k independent rows per probe). Use audited common unequal-advance schedule (m≥2 ⇒ p−h_bad≥k,F≥2t−1) to arrange all h_bad underadvanced owners sharing A_(t−1), all complete sharing A_t. Actual residual e vs e+k−1. All original pure-radial ranks and actual cycle prefix ranks on prescribed common spaces as audited.

Complete count p−h_bad=J K+s−h_bad. Separate J−1 perfect K supports (common A_t quotient a−t=m+2), each exactly K e=qstar k by audited nearinteger 3-core packet theorem with d0=2 and m1. The remaining joint support has H=K+s owners, of whom h_bad underadvanced and H−h_bad complete by gate. H is even, H=2q_B+2. Also H≤e+1: K≥s+2 implies H≤2K−2; m1≥3 gives e+1≥3K−2. h_bad even since t even. Thus can pair the underadvanced owners entirely among themselves.

## 2. Exact joint B+C packet reduction

Use same nested quotient actual 4-core reduction as prior moving theorems: A/A_(t−1) has dim m+3; kill m−1 rowkill A directions using (k−1) outside radials per row, k−H virtual labels, remaining r'=ρ+m−1 W fibers on e4. Name A_t/A_(t−1)=e3. Put own/virtual x_i in span(e1,e2,e4) and B labels b_i. Complete columns annihilate e3, underadvanced have additional C cell scalar. All H own columns have B residual row Q dim e+1 with diagonal zero, exact e variables per row. The h_bad underadvanced have free offdiag C (k−1 each). This is true original rank-open using physical outside labels and common nested A spaces, exactly previous proof.

Use h_bad−1 actual e3 probes supported on underadvanced, full-spark weights, killing selected-coordinate C and leaving one scalar in every other C coordinate. One mixed e3+e4 probe on same owners with all weights nonzero and nonzero on kernel solves k−h_bad C scalars; leaves h_bad selected-only B CONSTANT constraints. Thus after C elimination B dimension H e and extra constant rows on precisely the underadvanced selected coordinates. Combined C rank k(h_bad−1)+(k−h_bad).

## 3. Joint LOWER B rank at q_B pure probes: pair complement and residual load packing

Choose q_B pure B probes A=e2 and free common U q_B×H, H=2q_B+2. Pair all H owners, with underadvanced paired among themselves. Same distinct g per pair, t_i distinct, selected Q coordinate unit rows. For every selected coordinate l, q_B selected pure output rows and one virtual Cauchy node a_j=e_l^*,g same pair, kill exactly complementary 2q_B owner variables (rank-open generic U). Underadvanced selected coords additionally have their mixed constant row killing the mate scalar, since that mate also underadvanced and u0 nonzero. Other selected coords keep one mate scalar. For each unselected coordinate use two virtual rows assigned a pair, Cauchy complement kill, leave its two owner scalar variables. All these base rows independent q_B per virtual row and q_B per selected pure row, plus h_bad extra constant rows on underadvanced. Works at prefixes, true actual rank witness with Q-full open as earlier. Residual per-owner pair demand MΓ for underadvanced pairs, 1+MΓ otherwise. Their total per-pair demands sum T_pair=E0+(H−h_bad)/2, residual dimension 2T_pair.

If q_B even: assign MΓ to balance per-pair demands (fill underadvanced pairs with low demand first, then cyclic) and activate batches of q_B/2 distinct pairs, using freely specifiable coefficient arrays on their disjoint coordinate pools. Full-spark U and nonzero actual Loewner factors then supply one independent equation per participating owner, full q_B rows except last partial. All generic per-owner prefix ranks coexist. This is the previously audited exact pair activation.

If q_B odd: use sharpened cyclic load-balancing arithmetic (AOP-2-CyclicLoadBalancing-ContiguousHighInterval-UnitRange-Sharpening.md). There are H/2=q_B+1 pair classes, assign each to one cyclic consecutive two-output arc among q_B row labels with every offset represented and max multiplicity2. For per-pair demand tΓ≥0 or1 depending underadvanced or not, each aggregate arc baseline ≤2. Desired balanced integer circular output loads have sum 2T_pair, choose high entries a single consecutive cyclic interval. Since gcd(q_B,2)=1, difference cycle for arc weights has just +1,−1 (or all0), yielding integer aggregate W range≤1; common shift gives ΣW=T_pair. Thus each W=floor(T_pair/q_B) or ceil, and by odd gate ≥2 ≥ arc baseline. Allocate MΓ accordingly, total E0. In the true remaining residual variable chart, choose special U mapping pair owners to their two assigned coordinate output rows. For each remaining virtual probe row node t_j→∞ distinctly, use g_j fixed unequal all pair values and scale its a_j on each pair coordinate pool by t_j/(g_pair−g_j); actual Loewner factors tend to constant1. Then every output row is an arbitrary coefficient array on disjoint pair-owner residual pools, rank min(number virtual rows, balanced load) generic. Different output-row arrays may share entries but each individual maximal rank holds on nonempty open in SAME actual coefficient variables; intersect. Sum exact expected. Finite large t minor nonzero; residual coordinate chart fixed for all base-generic U, so final nonempty U/open intersects actual complement and selected constant-row rank opens, not requiring special U to satisfy base simultaneously. This is same actual cyclic limit proof as previous 4-core paired theorem, with sharpened positive weight gate, no arbitrary third matrices.

In either case, with k−H virtual nodes use prefix of independent base/residual row blocks or saturation, yielding B rank min(H e,q_B k+h_bad) on exact coefficient variables; true Q full rank obtained by intersecting determinant open with Q-full-row/column open at fixed selected Q rows as always. Because

    H e = (qstar+u) k + k/2 − s m1,
    H e − q_B k − h_bad = k/2 − s(m1+t)=: R_own >0

by gate (and R_own<k), this B rank is q_B k+h_bad. Combined with C elimination gives actual independent k(q_B+h_bad) rows. This is joint packet lower critical count, with residual R_own.

## 4. Joint UPPER rank, all own, and exterior perfect

For upper add one pure B probe count q_B+1=qstar+u+1. Partition H B variables into perfect K support with qstar probes and remaining s support with u+1 probes. Nearinteger 3-core packet theorem §3 gives exact all-q for all supported owner counts in this k/e family (or §2 since u+1≤qstar by K≥s+2). The s support saturates with u+1 since s e/k=s/2−s m1/k≤u+1. Thus actual B full via common nonempty rank opens in same literal B geometry, as in previous joint remainder proof. First h_bad−1 C probes + one mixed solve all C in terms of B, so upper saturation of whole joint packet at q_B+h_bad+1. Perfect complete supports plus joint correction give true independent own lower and full upper counts differing only one, with total

    D_own=p e+h_bad(k−1)= (J qstar+u+h_bad)k+R_own.

Exterior e0/k=1/2−s/k lies [1/3,2/3] by k≥6s; a−m=t+2≥4,N≥3k. Audited central ext-only exact theorem applies, w=a−m−1=t+1 prior exterior annihilator probes each unowned column, then perfect external count N e0/k (gate). Its actual rank opens meet all common original own physical cycle and packet rank opens; disjoint supported probes. Base q_base=(k−1)F+N(t+1), exact total adjacent critical external counts

    q_low=q_base+J qstar+u+h_bad+N e0/k,
    q_high=q_low+1,

actual independent/full since 0<R_own<k. By subset/add probes, every q_ext expected. This proves the declared whole local family.

Uniform splitting into these local middle widths when k|b gives expected rank at r=(b/k)p, unbounded denominator (gcd(k,p) divides 2s). This family is still a specified arithmetic moving near-half density, not all central fractions or AOP all ranks. Nonperfect exterior, even s or odd t not established here.
