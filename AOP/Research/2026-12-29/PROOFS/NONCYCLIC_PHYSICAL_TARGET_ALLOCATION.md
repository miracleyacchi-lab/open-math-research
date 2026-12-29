
# Exact noncyclic target-choice gate for physical multi-chain proof

A mathematical/combinatorial extension of the independently audited AOP-2-Three-Factor-Arbitrary-d-Physical-Perturbation.md. It uses its existing per-source-chain arbitrary p-target theorem; no new geometry or Lean verification is asserted here.

For a=p+2, P=p+d, b=P u+s, 0≤s<P, balanced chains have widths m_h=u for n_0=P−s chains (type0) and u+1 for n_1=s chains (type1), where u≥max(1,p−1). Their mark counts are k_0=(p+1)u−1 and k_1=k_0+p+1. The total r=(p+1)b−P, L=b+p. Each source chain must target itself and p−1 distinct foreign chains; the physical perturbation proof applies to ANY such target sets, shared by all its marks.

After including the self targets, write x_h^j for the number of extra edges to target h from distinct source chains of type j. EXACT feasibility of these integer arrays is:

    0≤x_h^j≤n_j−1_{h type j},
    Σ_h x_h^j=n_j(p−1), for j=0,1.

Necessity immediate. For sufficiency construct each type independently by a bipartite b-matching: source chains of this type have demand p−1, target chains have demand x_h^j, each edge capacity1 except source-to-self absent. For any subset T of target vertices the maximum total supply to it is Σ_i min(p−1, |T|−1_{i∈T}). If |T|≤p−1, this is n_j|T|−|T∩(type j)|, dominating the sum of its target demands by the pointwise upper bounds. If |T|≥p the sum is n_j(p−1), which also dominates by global demand equality. Thus all Hall/max-flow subset inequalities hold, and integer capacities give a simple edge realization. Equivalently this is the bipartite flow cut criterion. Joining the two type assignments and all self edges gives precisely the target conditions of the actual physical construction.

Now f_h=k_{type(h)}+k_0 x_h^0+k_1 x_h^1. At c≤r put g=r−c. The exact physical perturbation rank theorem gives a generic expected-rank witness if all untruncated deficits

    Δ_h=r−f_h−(m_h+1)g

have the same weak sign. Their sum equals total room abc−r(c+L). Thus for nonnegative total room require all Δ_h≥0; for nonpositive room require all Δ_h≤0. These are simply separate linear inequalities on each target's two integer counts. Necessity in this note is for feasibility of this exact common-sign method; no claim of necessary conditions for AOP.

One exact finite decision procedure enumerates the allowed pairs (x_h^0,x_h^1) for each target h with its sign inequality and keeps reachable cumulative pair sums, bounded by (n_0(p−1),n_1(p−1)), after each target. Initialize (0,0); append one permitted local pair per step, storing predecessor; accept precisely when the final state reaches both required totals. Hall sufficiency means no hidden graph constraint remains. The result then constructs a target graph by integer max flow. This can be implemented in Lean as finite arithmetic with a separate soundness theorem, no randomized or floating computation.

## Concrete new mixed-gate example

Take a=4,p=2,b=14,d=4,P=6,u=2,s=2,m=(2,2,2,2,3,3), k=(5,5,5,5,8,8), r=36,L=16. Use target extra edges (zero-based chain indices):
- 0→2,
- 1→3,
- 2→3,
- 3→2,
- 4→0,
- 5→1,
and every self edge. Thus each source has the required two distinct targets and f=(13,13,15,15,8,8), sum72=pr.

At c=29,g=7, the six deficits are (2,2,0,0,0,0), sum4. Ambient is 1624 and r(c+L)=1620; r=36 is the actual critical floor. Since 4≤a≤b≤c≤(a−1)(b−1)=39 and slack4, the separate balanced gap-four theorem (AOP-Floor-To-Ceiling-Small-Slack-20261230.md, independently audited) supplies the next rank37 filling; lower ranks follow by restriction. Thus every rank of (4,14,29) has expected dimension, using the actual physical target construction and gap-four promotion.

At c=28,g=8, deficits are (−1,−1,−3,−3,−4,−4), sum−16. The same rank r=36 is the actual ceiling (ambient1568, r(c+L)=1584), so filling is proved. The other critical floor at r35 is not proved by this rank's criterion alone.

Neither pointwise common-sign assertion is possible with any regular incoming p-target pattern (each target exactly one extra neighbor here). For c=29 every large target has zero deficit before its extra neighbor; any positive incoming weight makes a negative deficit, obstructing all-nonnegative. For c=28 each small target requires incoming weight at least 7, so must get an 8-weight large source; four small targets but only two large sources with one outgoing edge each, impossible. Thus the noncyclic method genuinely improves on all regular patterns, not just a particular ordering of the cyclic assignment. It is a finite parameter gate, not all-rank completeness for all formats.

Exact JS integer DP exploratory run found further feasible cases that fail the regular pattern check, including (p,b,d,c)=(2,5,2,9),(2,6,2,11),(2,9,4,15),(2,9,4,16),(2,15,4,31),(2,15,4,32). Those are reproducible arithmetic candidates: each needs its explicit graph / full theorem checks before claiming AOP closure at any format. No extrapolation from these examples.
