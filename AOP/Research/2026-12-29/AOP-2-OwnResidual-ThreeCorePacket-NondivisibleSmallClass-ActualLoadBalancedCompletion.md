# Own residual 3-core packet: nondivisible small owner class and actual load-balanced completion

30 December 2026 JST. PAPER theorem, no Lean. This extends the previous nondivisor cyclic-load-balancing packet to r NOT dividing h, with a real rational small-class kernel chart. It remains isolated supported-packet rank, not full global own/exterior AOP.

Use exact 3-core packet setup: h selected own columns all share t earlier killed A directions, a−t=m+2, total original p=mk+ρ≥k, e=k−ρ−m≥0. The actual packet conormal rows B_i∈Q with diagonal zero, Q dim e+1, true Loewner coefficients as in previous sources. Let

    h=qn+r, q,n≥1, 1≤r<q, h≤e+1≤k,
    g=gcd(q,r), Q0=q/g, R0=r/g,
    t0=h mod r, 0<t0<r,
    s0=floor(h/r), E0=e+1−h, T=s0(r−1)+E0.

Assume s0≥Q0 and sufficient width gate

    T ≥ Q0 [ Q0(t0+1) + (r−1) ceil(s0/Q0) ].         (Gsmall)

Then q additional actual AC radial probes on this h-column packet attain generic expected rank min(qk,h e). If t0=0 use preceding cyclic-load theorem or divisor case. (Gsmall) not necessary; no claim when insufficient #full classes. The small residual from remainder class is handled at the SAME actual U chart, not dropped.

## 1. Physical group base, including one small class

As in prior exact reduction choose selected Q basis rows a_i=e_i^* (i≤h), all selected t_i distinct, physical x_i=(γ_i,γ_i t_i,1), γ_i=1/g_i nonzero. The q probes have A=e2 and shared arbitrary C weight matrix U q×h. Literal output at middle coordinate j is U diag_i((g_i−g_j)/(t_j−t_i)) (a_j(v_i))_i, self omitted, variables V_ii=0, h e total. All virtual j>h row variables a_j,t_j,g_j freely selectable (distinct t, nonzero g). These formulae follow true 3D cross normalization and actual outside radial labels, as established previously.

Partition h owners into s0 full classes Γ size r and one small class Λ size t0. Assign same g_Γ within each class, distinct nonzero values across all classes including g_Λ. For each selected coordinate l in full class Γ, selected row plus n−1 virtual rows with a_j=e_l^*, g_j=g_Γ and distinct t kill exactly complementary qn owners by generic square Cauchy stack. Remaining V_{i,l} for i in its class except diagonal only. Assign all unselected coordinate labels l>h to full classes (counts M_Γ chosen later), use n virtual rows same g-class and a=e_l to kill complement, leave r variables in its class. Each base stack rank qn is nonempty open in U at any fixed legal nodes, as in prior theorem.

For a selected coordinate l∈Λ, use its original selected output plus n−1 same-g_Λ virtual rows a=e_l^*, t distinct. Their qn equations act only on complement of Λ (h−t0=qn+r−t0 variables). For generic U their rank qn (we show actual witness next). Thus residual on that coordinate consists of t0−1 untouched same-small-class owner scalars, and a genuine (r−t0)-dimensional kernel of the Cauchy complement matrix. This small complement kernel cannot be assumed coordinate on generic U. We retain a rational basis chart.

## 2. Special coordinate U^0 with actual small-class rank and split residual

Partition q output coordinate rows into Q0 blocks size g. Since g divides qn and r, t0=h mod r also divisible by g; hence r−t0 and t0 are multiples of g. Assign full class Γ owner columns of U^0 to r consecutive distinct output coordinate unit vectors, starting at offsets 0,r,2r,... modulo q, in sequence over all s0 classes. Total complement owner columns h−t0=qn+(r−t0), so each output row has n such columns, plus one on the first r−t0 output rows (high set). These high rows are a union of g-blocks. Starting offsets divided by g cycle all Q0 possibilities because gcd(Q0,R0)=1; since s0≥Q0, every offset occurs, with multiplicities m_a≤ceil(s0/Q0). Place the t0 small-class owner columns on distinct LOW output rows, choosing a union of t0/g g-blocks (possible since q−(r−t0)>t0 for r<q). Thus small owners do not share a high output row.

For a fixed selected l∈Λ, its n actual complement Cauchy nodes (including t_l) yield at U^0 independent output-row matrices. Each low output has n complement owner columns, each high n+1; with nonzero column factors g_i−g_Λ and distinct legal nodes, square/rectangular ordinary Cauchy rank is n. Hence complement base rank exactly qn at this SPECIAL U^0, not merely generic. Its residual kernel splits into one line for each high output, with support only in that output's n+1 complement columns. Select fixed pivot minors nonzero at U^0, giving a rational basis of the whole small complement kernel on an actual U-open chart around it. The coordinate split is only used AT U^0. At generic U use this true rational kernel basis.

For every such high line v (for each selected l∈Λ), the scalar

    Σ_i (g_i−g_Λ) v_i

over its n+1 complement labels is nonzero. Indeed w_i=(g_i−g_Λ)v_i satisfy n distinct Cauchy zero evaluations; their rational function with n+1 distinct poles has nonzero numerator of degree≤n and n distinct roots, so degree exactly n, whose leading coefficient up to sign is Σ w_i. Thus choose a fixed nonzero g_* near but not equal g_Λ, distinct from all class values, for which Σ_i(g_i−g_*)v_i≠0 for ALL high lines (finite forbidden values).

At special U^0 the small residual variables map in final large-node limit as follows: for each high output, one scalar per selected Λ coordinate l, i.e. t0 scalars; for each output carrying one Λ owner, its own t0−1 other Λ coordinates give t0−1 scalars; other output rows get zero. These two sets disjoint by construction. Denote small row load b_u=t0 or t0−1 or0. It is constant on g-blocks, call b_b, and total over q rows equals t0(r−t0)+t0(t0−1)=t0(r−1), the actual small residual count.

## 3. Integer main loads balanced in presence of fixed small offset

Assign MΓ unselected coordinates to full classes, MΓ≥0 and sum E0, to be chosen. Their per-owner residual demand t_Γ=r−1+MΓ; aggregate full-class weight sum T=s0(r−1)+E0. For cyclic start offset a among Q0 blocks, W_a=Σ_{classes starting a} tΓ, need W_a≥m_a(r−1). Main output load in block b is convolution of W over the R0 consecutive starting offsets whose arcs cover b.

Choose desired TOTAL balanced integer block loads Ltot_b (floor/ceil of [R0 T+Σ_b b_b]/Q0), with sum R0 T+Σ b_b. Prescribe main loads L_b=Ltot_b−b_b. Their sum R0 T, and consecutive differences absolute ≤t0+1 (balanced total differs by at most1, small offset varies by at most t0).

Solve integer convolution via same gcd-cycle proof as preceding note: difference equation W_b−W_(b−R0)=L_b−L_(b−1) is one cycle since gcd(Q0,R0)=1, RHS sum0. Recursively obtain integer W with range≤Q0(t0+1), then convolution−L constant c; summing gives Q0 c=R0(Σ W−T), so Q0 divides Σ W−T. Add common integer shift to get sum T and c=0. Range preserved, min W≥T/Q0−Q0(t0+1), which by (Gsmall) is ≥max m_a(r−1). Distribute each W_a among its full classes with individual demand≥r−1; their excess MΓ sum E0, so actual unselected coordinate assignment possible. The resulting TOTAL loads on all q row coordinates are balanced, each block's Ltot repeated g times. Their sum is rT+t0(r−1), precisely total residual variables after all base stages.

## 4. Final large-node exact limit on the actual residual chart

Fix the designed main class coordinate assignment and choose J further virtual rows j with g_j=g_* as in §2, t_j=L τ_j, τ_j distinct nonzero, L→∞. In each a_j on a full-class coordinate multiply desired coefficient by t_j/(g_Γ−g_*); on the t0 selected Λ coordinates multiply by t_j. Literal Loewner factor (g_i−g_*)/(t_j−t_i) has then the respective finite limits.

At special U^0, full class owner variable appears only in its assigned output row with exactly the desired coefficient; different full class coordinate pools disjoint. Small same-class owner variable similarly appears in its distinct low assigned row with nonzero scalar (g_Λ−g_*). Every high complement kernel line supported over owners of that same high output yields coefficient a_(j,l) (before t_j scale) times Σ_i(g_i−g_*)v_i, nonzero by §2. No other output component. Within each fixed output u, its small variables have distinct coordinate l (same-class owner lacks own diagonal, high lines one per l), and full-class coordinates disjoint from these and each other. Thus its whole J×Ltot_u ideal coefficient block can be chosen arbitrarily, up to fixed nonzero scalar factors on columns. Different output rows share many coefficients (not assumed independent), but each maximal row-block rank min(J,Ltot_u) is nonempty open in the SAME free coefficient arrays. Their simultaneous intersection gives total ideal rank Σ_u min(J,Ltot_u)=min(qJ,rT+t0(r−1)) because total loads balanced adjacent integers and output/variable slots disjoint. At finite large L an actual rank minor remains nonzero at this special U^0.

Now restore generic base success for the FULL classes: use the fixed rational small-complement kernel chart from §2, computed for generic U by true base equations, which is valid at U^0. Full-class residual coordinate variables are fixed as in §1 for every U where their base Cauchy complement ranks hold. The final rank determinant on the direct sum of these full-class coordinate variables and SMALL ACTUAL KERNEL chart is a rational function of U and the chosen final a_j arrays, nonzero at finite L and U^0. Hence its nonzero open meets all full-class Cauchy base rank opens in SAME U (each individually nonempty) and small-chart pivot opens. This is a genuine joint physical construction despite special U^0 not generally having all full-class base ranks; no substitution of arbitrary small kernels on generic tuple. Fix such a common U.

## 5. Count and Q rank, all width cases within the stated gate

All initial selected rows and n−1 virtual rows for each of h selected coords contribute q independent equations per row in generic base, including small-Λ qn rank. All E0 unselected coords each use n virtual rows. Additional base node count h(n−1)+E0 n=n(e+1)−h. If only a prefix of these is available, row rank independent. Otherwise J remaining virtual labels give preceding maximal residual rank, with residual count

    rT+t0(r−1)=h(r−1)+rE0 = h e−q n(e+1).

Thus total exact rank min(qk,h e) on coefficient variables. As previous sources, if a special row-sign prefix has Q matrix deficient rank, retain its maximal coefficient-matrix minor (nonzero polynomial in all free virtual a_j at fixed selected a_i=e_i^*) and intersect with Q-full-column-rank, all actual rows nonzero. Then residual coefficient description comes from actual physical Q and W, with actual original outside radial labels and common killed A quotient. t nodes and nonzero g values can be retained. No affected dimension replaced by a different problem.

This completes the stated isolated arbitrary-q packet gate even for r∤h. It does not solve s0<Q0 (for large r compared to n gcd(q,r) in central ratios), smaller widths outside the conservative load bound, unequal prior advances, or general full own/exterior joint rank. Those are separate proof obligations.
