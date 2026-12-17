# FIRST_1000 near-diagonal terminal leaf: common real configuration

Paper audit, strict H3 only. Input NEAR_DIAGONAL at 26e3d507,
2026-12-16/exact-contact-flags-and-additive-band/, and its literal SPLIT_GLOBAL
input at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69,
2026-12-16/affine-fiber-and-split-global-ranks/. Workstream prefix
Friedland/Workstreams/RECT-H3/. The latter inherits G49/G51/G52 and subordinate
normalized local-rank theorems; the present audit does not reprove them.

**Width.** In FIRST_1000 §7 put t=c−L and assume a≥1000, 1≤t<100 and
the preceding bounds of that branch (in particular b>.11a³).
Then (at−1)(2a−4+t)<99a(2a+95)<.22a³<2b, and b≥3t+8.
Subtracting abc/(L+c) from a(2b+t)/4 gives
at(2a−4+t)/(4(2b+2a−4+t)) strictly between 0 and 1/4. The uncorrected
value is in (1/4)Z; even when integral, subtraction by less than 1/4
does not change its ceiling. Thus R=am+h with m=floor((2b+t)/4),
y=2b+t−4m, h=ceil(ay/4). Put d₀=2m−b=(t−y)/2.
Do not conflate d₀ (owner-size offset) with FIRST_1000's t.

**Budget.** For d₀≥0 use balanced bits u_i and full edges i→i+1. Each
four consecutive bits sums to at least floor(4h/a)≥y, by telescoping
the lifted floor sequence. Recipient i+3 has derivative deficit x
as in NEAR_DIAGONAL. The subtracted product is at least 2 if d₀≥1
(for y=0 all bits vanish), absorbing u+v. If d₀=0 use respectively
v=1, h≥1 and the positive product, or v=0, h≥u. Hence x≤m d_i.
The local columns satisfy M_i−K_g≥d_i−1 and d_i≤K_g−1 because
b≥3d₀+8. The only square active exception has d_i=1 and x≤m−1:
if y−u=1 then h≥u+1, and if y−u≤0 no additional rows are needed.
One duplicated retained color and one discarded label satisfy the
SPLIT_GLOBAL terminal-pair rule. No unsplit square lemma is used.

For d₀=−1 necessarily t=1 and b=2m+1. Use l=floor(a/4) low
owners, each followed by at least three high owners. Low targets
need m+l; the first high after a low needs max(0,m−h+1);
all other highs need zero. Sending from the first and second high
as prescribed gives these budgets. The second high has at least
two waste labels: if m−h+1≥0, there are h−l≥2; otherwise there are
m+1−l≥2 by a≤2m+1 and m≥4. The first high has m retained of one
color and a waste label. Source and full-receiver exclusions hold,
including wraparound. Only ordinary-only low donors can have
M_h<K_g: at each low target both active split donors and their
full receivers are high.

**One real configuration.** Fix one receiving block. For rank of its
active rows use SPLIT_GLOBAL §§3,5 (and the cited single-donor
tests), then its same-target pooling §6. In the odd first gap,
other low donors that fail M_h≥K_g do not occur in the foreground
receiver quotient or in the coefficient constraints of either
active donor: their labels are exterior ordinary only, and
both active full receivers are high. For the fixed receiving
map P_g their middle columns can be freely prescribed in its
quotient before taking the target-rank open. Indeed the generic
list of m<K_g independent projected columns admits independent
lifts; this is a dense open of the free column variables. Their
third projections are similarly free, since none of their labels
was removed. Thus any ordinary rank step is a nonempty condition:
the rank-one images span the receiver tensor space, so a proper
span can be enlarged by one of them. Generic column independence
is an additional nonempty open even if a step is first witnessed
at dependent columns. Neither the probe donor's own quotient nor
the rank of another target is held fixed during this test.

For each target the result is nonvanishing of one assigned
minor on the **same** raw quotient, basis and third-factor
parameter space of SPLIT_GLOBAL. These coordinates are real and
rational charts of irreducible open families. Different witnesses
of nonvanishing are allowed; the product of their minor numerators
and required denominators is a nonzero polynomial and is nonzero
at a real point. At this one real configuration the assigned
matrix has full rank. These assigned coefficient rows are not
regarded as actual rows directly: use §4's triangular monomial.
Each last-parameter coefficient is confined to the terminal pair,
with identical retained color if both rows occur. Thereafter,
descending in the label index, a prescribed coefficient cannot
come from any lower row, and all higher rows have already been
fixed. The combined assigned minor is therefore a nonzero
coefficient of a joint limiting minor. Choose real parameters
again to make that minor nonzero, then reverse the nonzero
small-parameter limits τ, ε, δ in SPLIT_GLOBAL §6. This yields
one genuine real rank-1 point configuration, not separate target
configurations. Integer interpolation uses the total degree
bound 2abc for its ordinary polynomial tangent maximal minor.

**Scope.** M: exact terminal width and all boundary parity cases,
extension of ordinary completion, and local-to-common assignment
connection using SPLIT_GLOBAL. Inherited: the stated single-donor
local rank and SPLIT_GLOBAL geometric/perturbation lemmas. No
finite rank check, Lean, or GitHub update; no inference at t≥100.
