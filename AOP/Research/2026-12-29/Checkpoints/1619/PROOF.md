# Compact 3×2 actual raw-overlap receiver gadget — stronger even-denominator marked base guards

Immutable improvement of actual repeated-pair hub SHA256 `6c8a734f4ae1a2fdee5e7bc241ee9a09ac01ee040ee5b3b5295689f8487b493d` + parity extension SHA256 `21f15fde7ef364334787b9ca7a0c5e6ffbb555c2ba502086de36a93a2f2f41cf`. All source rank/kernel and actual physical/common release proofs identical. New gadget replaces 4×2 occupied-row line cells by just 3×2, no extra aux label. Independent review. Not general AOP.

Keep same literal raw-perfect marked root, q even,d1/2,a>=5,b>=a, q|G,b−a even,p=dG/q>=2,2p<=a, t=a−d>=3,J=b−t,Ppair=(q/2−1)*p, δ=2Ppair. Require now only

```
floor((t−2)/3)*floor(J/2) >= Ppair.
```

Partition all free cols into coordinate pairs (one lone last if J odd), reserve two owned rows outside gadgets; partition remaining into blocks of three rows. Cartesian row triples/col pairs give disjoint 3×2 gadgets, enough by displayed guard. Each source repeated pair uses one gadget: three distinct owned rows i,j,k, free cols β,γ; actual original source owner core marks

```
p=(e_i+e_j)⊗f_β,
p'=(e_j+e_k)⊗f_γ.
```

As actual low binary auxiliary labels, each own pure core gives two independent constraints, kills line cells i,j at β and j,k at γ (four cells; target owned row split lines distinct). Only cells k,β and i,γ of gadget remain. Physical true two raw overlap columns with common chosen target direction z (one minus sign) evaluate cross cores (e_i+e_j)⊗f_γ, (e_j+e_k)⊗f_β; shared middle-row cells already killed. Each kills one of the two remaining scalar cells, choose z avoiding annihilator of their distinct line covectors. Thus full genuine six variables by exactly the TWO ORIGINAL owner radial labels (rank2 each) and true two physical single columns. No extra pure aux, no independently free physical rate for pair. Cross source repeated raw overlap relations persist and generic source basis argument unchanged.

Remaining low conormal fill: in each actual paired free column set (β,γ), EXACT same triple gadgets selected in both cols, hence identical remaining owned row sets, same parity. If remaining owned rows even, pair all within each col with distinct line covectors. If odd, choose one leftover in each col from two distinct reserved owned rows; pair all others within col then pair leftovers by literal row-sum × column-sum, cross cells already filled (reserves not in gadgets). Every free-row/free-col plane one pure label. If J odd, lone column untouched by gadgets: pair all its owned rows if t even; if t odd leave one scalar line, to pair with one free-row owned-col line as original d1 odd-t/J-odd case. Free-row owned-col line strips if t even pair all; if t odd,d1 pair the one leftover with lone outside one (distinct owner index, crossed cells already zero); if t odd,d2 pair two free-row leftovers at distinct owned cols (crosses already filled), all remaining even strips within rows. This handles all parity cases because b−a even, J parity d. Exact same total genuine radial labels by dimensions: (raw conormal−δ)/2=n−t. No extra image assumptions. Thus full low raw independence + δ actual physical transfer, release masks and intersect true high saturated source K opens as previous proof.

## Sufficient analytic envelopes for minimal marked perfect boundary seed

As original application, if exact perfect upper boundary has reduced even denominator q, d∈{1,2}, q<=τ<=a−2, a>=22, and threshold decrement <1, minimal marked b'=a+q−2+j, j even between0 and q−2. Set x=q+j. p=d(2a+x−4)/q integer. Need p>=2,2p<=a; for q>=10,d1 or q>=22,d2 these hold a>=22,q<=a−2 by direct bound; for smaller special numerical ranges below check exact guards (indeed d1 q8,a>=26; d2 q>=10 with a thresholds satisfy). Threshold decrement <1 is 4d(a+q−2)<aq+2d; true for displayed ranges. Gadget need Ppair=(q−2)d(2a+x−4)/(2q).

For d1, t=a−1,J=x−1 odd; capacity >=(a−5)(x−2)/6 (floor((a−3)/3)>=(a−5)/3). At j=0 (x=q), compare and cancel q−2: sufficient q(a−5)>=3(2a+q−4), i.e.

```
(q−6)a >= 8q−12.
```

As x increases, capacity grows with slope (a−5)/6 and need slope d(q−2)/(2q)<1/2, so inequality at j0 suffices for all j>=0. Hence d1 every q even>=10,a>=22, plus q8,a>=26. Exact guard may improve.

For d2, t=a−2,J=x even; capacity >=(a−6)x/6. Need Ppair=(q−2)(2a+x−4)/q. At j0 sufficient

```
a*(q²−12(q−2)) >= 6q²+6(q−2)(q−4).
```

Capacity slope (a−6)/6>1 and need slope (q−2)/q<1 for a>=22, so j0 worst. Reduced d2 even q necessarily q≡2 mod4,a odd. Thus q>=22 (q<=a−2) all a>=q+2: for q>=22 coefficient positive and plug a=q+2 gives q³−16q²+36q+48>0 (expansion), growing; a thresholds q18 a>=25,q14 a>=37,q10 a>=223 also meet. Exact packing may improve. This extension covers variable q with lower thresholds than original, preserving exact source geometry, no numeric sweep or general odd-q claim. Original denominator4/6 actual families cover their specific smaller categories. Independent review required.
