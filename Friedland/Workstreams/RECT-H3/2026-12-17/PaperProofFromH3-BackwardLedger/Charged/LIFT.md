# Exact lifted dependency for the seven charged PACKETS31 formats

Fixed inputs: FIRST_GAP §1 at 86a6ee8426471beec4089b22aa4eda229bd8e4aa;
PACKETS31 and data at 406860f29b06ae98dba887dbedf753496ea0803d;
SPLIT_LADDER §4 at 1660eff1a996e3ec08a68beabc19a621409667b0.
We verify the actual-pivot bridge, not a finite tangent rank replay.

## 1. Derive the exact row equation

With cyclic full destination f=i+1, take
X_j=e_i+δ(s_j e_f+θ∑_{g≠i,f} v_{jg}e_g) at each donor label j.
For an evaluation h and j≠h, take the third arm at j with
velocity z_h less the middle arm at h with velocity y_j, and
divide the difference by δ(s_j−s_h). Before any limits it is
exactly (e_f+θ∑(v_{jg}−v_{hg})/(s_j−s_h)e_g)⊗y_j⊗z_h.
The j=h term is the pure first arm e_f⊗y_h⊗z_h.
Combining with w_j, then quotienting by e_g⊗im Y_g⊗C, gives
F_i w⊗z_h at f plus θ D_{ihg}w⊗z_h in the other g≠i,f.
Here F_i=P_fY_i; D has the displayed divided difference and
zero diagonal. The quotient is justified by retaining the
third arms at δ=0; the displayed rescaled rows are honest rows
at nonzero δ and have finite limits. Similarly keep the middle
arms e_f⊗B⊗z_{f,j} at δ=0 for own slots, confined to f.
All remaining pure first arms in block f are actual ordinary
rows depending on exterior labels only, supported precisely at f,
and have no θ term.

Work modulo own slots, but before removing incoming slots.
For the N_f ordinary rows, decompose their third factors
along the incoming span and an arbitrary complement:
    z_α mod own = ∑_h c_{αh} z_{ih} mod own + z'_α.
The incoming coefficients are unique for this chosen splitting.
Write O_f(λ)=∑_α λ_α P_fy_α⊗z'_α. For λ in ker O_f, put
    T_h(λ)=∑_α λ_α c_{αh} P_f y_α.
Then the ordinary combination has *exactly* incoming component
∑_h T_h(λ)⊗z_{ih}. Lift T_h to any w_h by F_i. Subtract the
explicit rows of the first paragraph at each h, plus own-slot
middle arms for the part erased in forming the own quotient.
There is now zero component at f; divide by θ and obtain at g
the joint image −∑ D_ihg w_h⊗z_ih. A different lift changes this
by the existing ker F_i rows. When subsequently removing other
incoming slots via the θ=0 pivot, the N_f dependencies are not used
to fill the ordinary base: that base uses a disjoint complement
of ker O_f. This orders the θ operation before removing recipient
quotients and does not insert θ-dependent substitute directions.
All equations apply over R with rational kernel charts.

## 2. Exact simultaneous coefficient surjectivity

The receiver f has **one** full predecessor i. Therefore the
same O_f dependency pool is charged only by this single donor;
no other donor making coefficients at another f' has a budget
claim against this pool. Sum costs for all charged packets of i,
counting one direct-sum component for every evaluation h.
Because |J_h|≥d_i and every restricted d_i-coordinate minor of W_i
can be assumed invertible, the omitted d_i pivot coordinates
leave a basis of coordinate classes in C^{J_h}/W_i|J_h.
Ordinary surplus is N_f−K_f e_f, which bounds the total number
of classes for this i, not the individual packet costs separately
(CHARGES.log verifies this donor by donor).

To realize this rank, first fix generic own/incoming Y,Z at f.
For each chosen coefficient class (h,j), devote a different
exterior ordinary label α. Choose z_α=z_{ih} and P_f y_α=F_i e_j.
Then O_f(α)=0 but c_{αh'}=δ_{hh'}, so its unit dependency maps
to precisely the selected class. Such an α can be any exterior
label; its data are not involved in F_i or the incoming basis.
Other exterior labels still number at least K_f e_f; prescribe
their quotient product pairs to include an actual coordinate
product basis. This witnesses both full ordinary rank and
surjectivity of the real map in (4). Coincident third labels
in this witness are harmless: require ordinary-rank pivots,
coefficient rank and the unrelated full-configuration predicates
as nonempty opens of the same raw data before making the final
choice. On the ordinary full-rank chart the basis of ker O_f
is obtained by solving against the pivot columns, so the witness
is genuinely an open rank test. One cannot just assert that
ker O_f has enough dimension and then take arbitrary lifts.

Keep η packet separation first, followed by ζ suppression of
plain velocities (their existing kernel rows are divided by ζ).
At fixed internal parameters the diagonal divided differences
for charged pairs are all nonzero. By (4), linear combinations
of actual overflow rows supply any desired quotient class.
Subtract existing W_i rows at the matching h to remove the
remaining unwanted coefficient representatives. Now each
individual coordinate in C^{J_h} is attained before projection
to any receiver. For distinct colors with repeated direction
vectors as in PACKETS31, the powers in V_j make all vectors
distinct; the subsequent ρ limit gives the intended pure direction
for every ordered cross. In the exceptional packet (0,0,1,2),
two evaluations have two surviving coordinates and two have
three, so the corresponding cost is 0+0+1+1. Use exactly these
isolated rows, not an abstract extra two product slots.

## 3. No cross-donor interference

The coefficient open at f already includes all charged packets
of its predecessor. A label used in the *test* for f may be
used in a different test for f'; these are not simultaneously
imposed coordinate substitutions, but witnesses of nonzero
polynomial minors on one raw irreducible family. On the final
common real point each overflow combination uses ordinary
rows originating in its own f block only; these are distinct
first-arm directions even if their physical labels coincide.
For each g, the candidate residual row lists have single-receiver
support in the common limit. The same-real-variable reverse
conditioning proof in SPLIT_LADDER §4 applies, and its rank opens
intersect all coefficient opens. There is no multiplication of
the number of geometric tangent vectors by treating the same
dependency as a different pool at two destinations.

Therefore the seven charged formats use the actual Jacobian
rows under the listed fixed SPLIT_LADDER input, no independent
modular tangent check necessary. The other 24 PACKETS31 formats
use only the existing plain case. No claim of independently
reproving the other LOWER branches or H3 globally.
