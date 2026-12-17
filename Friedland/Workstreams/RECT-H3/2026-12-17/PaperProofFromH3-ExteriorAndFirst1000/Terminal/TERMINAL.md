# FIRST_1000 terminal seam, paper audit

Source: FIRST_1000 §§1, 4, 6–7 at e4a9da0519249347ba7059daf27d2121e06b2634,
small-axis-and-width-free-reductions; its EFFECTIVE_FIRST_10000 (F10) input is explicitly frozen at c4d230998d81df0fa3472ba8ca5e3970793d72d1. This note supplements the existing large-axis handoff. It does not re-prove the old code, two-node contact, or SECTOR.

Let D=c−L and Q=floor(abL/(L+c))/L. Remove D≤0, small deficit, and the globally disposed budget regions using the inputs of FIRST_1000 §1. The surviving cases partition into X=b/a≤6, X>6 and Q≤.15a, and Q>.15a. The last implies X>2780 by the strict width inequality (1). Its two terminal branches are D≥3L/a and 1≤D<3L/a; equality belongs to §6.

## Long branch (§6)

In the first row of (14), .15a<Q≤.30a implies c≥1.1b: since X>2780, c<1.1b would imply Q≥a/(2.1+1/2780)−1/L>.47a. The latter inequality also supplies the third-row stronger width X>97900, without assuming that width as an input. Hence the other two rows, Q>.30a with c≥1.1b and c<1.1b, form an exhaustive disjoint partition. Equality 1.1b goes in row two. Strict constants follow from evaluating (1) at a=1000 and using monotonicity of (q−23/a)(q−2/a)^2; in particular a²/b<.041 in row two.

For clarity, the normalized upper rank C m/ρ+1/Q+C m/L is bounded by
(1.006/8+1/150+1.006·3.3/2780),
(1.035/8+1/300+1.035·8/24590), and
(1.71/12+1/470+1.71·6/97900), respectively. They are strictly below
.135, .135, .15. If f bounds ρ/a, the discarded fraction is bounded above by
(1/1000+λ f+λ f²/(1/4−1/150))/(x₀ r₀), where (x₀,r₀) are the two lower bounds
in (14). Taking f=26.4,64,72 gives respectively <.21,.21,.09. The local bound
h≥3q'/4>.11a implies choose(h+3,3)>(.11a)^3/6≥72a at a≥1000.
The rank lower boundaries exceed the targets, since .79·3/16>.135
and .91·3/16>.15. These are arithmetic checks only, not renewed proofs of the
nodal estimate, old full-spark-code generation, or simultaneous isotropic limit.

## Near branch (§7)

With D<3L/a and X>2780,
Q>a/[(2+3/a)(1+1/2780)]−1/L>.498a.
Thus (1) gives b>(.498a−23)(.498a−2)^2−a>.11a³.
Also 310(a+D)/b < 310a/b+930(1+1/2780)/a <1 at a≥1000.
For 1≤D<100, (aD−1)(2a−4+D)<99a(2a+95)<.22a³<2b. At D=100 the Hall
branch applies, not this tested short-width criterion.

In the Hall branch the target graph contains every edge at circular interval
distance at most m₀/2 after ordering, and does not include an uncharged edge:
take precisely this edge set. For a proper set of donors, expand its occupied
union by m₀/2 on both sides. This is contained in the union of neighboring
targets, so each gap contributes min(G,m₀) to the real measure slack. Each
outside gap contains a complete donor of length ≥m₀−1, so gap slack ≥m₀−1.
Charge only edges with outside donor and inside target. A target meeting both
end neighborhoods can be assigned to either, not counted twice when balancing.
For each end the first, second, third donor contributions are ≤15,3,2,
and all later outside donors contribute zero: target start ≤m₀/2 and target
length ≤1.5m₀, whereas a fourth donor starts ≥3(m₀−1).
Consequently subtracting the bound p₀ per edge leaves Hall: per-gap penalty
≤40p₀≤120m₀/154<m₀−1 at the available m₀. This endpoint audit does not
replace the fixed residue correction or its genuine SECTOR realization.

**Dependency/quantifier conclusion.** This arithmetic pass found no seam
between the analytic branches and no obvious cyclic reference: F10 is an older
construction/lemma package, not invoked for its threshold theorem to infer the
younger threshold. The reduced/unreduced uniform differential result in the
large-axis handoff does not automatically establish the F10 §5 old-code theorem
used here. For end-to-end independent sign-off, still track the actual moving
radial correction that produces the code at fixed generic old pairs, and the
simultaneous isotropic degeneration/direct sum from F10 §5; inequalities in
(14) cannot establish those. No finite rank scan, Lean, or publication performed.
