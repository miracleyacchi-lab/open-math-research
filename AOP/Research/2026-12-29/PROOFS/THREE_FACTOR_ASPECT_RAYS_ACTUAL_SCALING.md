# Three-factor rational-aspect rays from actual mixed-column blocks

30 December 2026 JST. Generic-rank and upper-secant results only; not lower critical rank or complete AOP. Uses the retained exact pure two-arm rank theorem from user's [H3 Row-Gale §3](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-15/chat-research-archive/h3_row_gale/PROOF.md), blob f4d510657c195d47f62e2db861939219fa4bc49e. That theorem cites and rederives prior three-dimensional Euclidean-pole core. This deduction uses its actual shared physical rank result, not arbitrary pure subspace placement.

## Amplification

Fix integers b_0≤c_0≤2b_0 and r_0=3b_0c_0/(b_0+c_0) integral. Assume the actual r_0 tangent sum fills (3,b_0,c_0). Then for every n≥1 the true nr_0 tangent sum fills (3,n b_0,n c_0), so nr_0 is its exact generic rank.

Decompose B,C into n matching direct summands B_i,C_i of these widths. Put r_0 actual marks in A⊗B_i⊗C_i for each i. The own-block tangents restricted to A⊗B_i⊗C_i fill by the base hypothesis. For each off-diagonal A⊗B_i⊗C_j obtain the actual C-arm of every i-label into C_j and every B-arm of j-label into B_i. The pure two-arm theorem with common factor dimension3 and variable factors of dims b_0,c_0 gives exact codim max(0,3b_0c_0−r_0(b_0+c_0))=0, since r_0≤2b_0 and r_0≤2c_0. To match the old notation take d=b_0,y=c_0,z=3, β=q=r_0 in its nonextreme range β≤(z−1)d and q≤(z−1)y. Each block span is completely physically supported: B/C variations into a distinct actual block create no unrelated cross term, and own-block restrictions are actual allowed variations. Each off-diagonal condition is nonempty open in its own involved source factors (the groups' A, B or C factors are independent freely variable for that single block), so finite intersection with all own-block opens yields simultaneous actual spanning. Parameter-count ceiling is nr_0 because
  3n² b_0 c_0/(n(b_0+c_0)+1)=nr_0−nr_0/(n(b_0+c_0)+1)
lies strictly between nr_0−1 and nr_0, using r_0≤3(b_0+c_0)/4. This also confirms the generic rank reverse bound. Higher secants fill by padding. The analogous independent floor conclusion is not claimed: ordinary own blocks spend surplus r_0 each, which needs repair for a global floor.

## Two explicit nontrivial families

Use the independently audited sparse osculating transfer theorem in AOP-2-H3-Osculating-Blocks-Physical-Transfer.md. At a=3,p=1, if r=2b−P with P|b, the expected tangent dimension at that rank holds for every c. Thus both following families furnish their base r_0:
* u≥2: b_0=u(3u−1), c_0=(2u−1)(3u−1), r_0=3u(2u−1).
* u≥3: b_0=u(u−1), c_0=(2u−3)(u−1), r_0=u(2u−3).

In either case r_0=3b_0c_0/(b_0+c_0), 2b_0−r_0=u divides b_0, and c_0 is between b_0 and 2b_0. So the base full rank genuinely holds by the sparse theorem and nr_0 is exact generic rank on every integer dilation of each aspect. Examples are (3,10n,15n), (3,12n,15n), (3,24n,40n). For fixed u and n→∞ these are linearly interior, not bounded-distance near imbalance. Some overlap prior literature/other sufficient results; no novelty priority or all-rank claim.
