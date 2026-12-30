# Min3 lone binary c=2b−1: actual κ1 cube-star upper repair (and full high strip)

Mathematical proof candidate for independent audit. Format pure (2,3,b,c), b≥3, c=2b−1. Exact odd upper critical p=4b−3. When b=3 this is perfect p=9; for b>3 other critical p−1=4b−4 even. This fills the a=3,t1 gap in previous selective collision high strip. No claim all c below strip or global AOP. New mechanism is exact coordinate cube-star pair matching, genuine rank-open intersection, no arbitrary ambient matrices. Base witness tables and modular data immutable companion AOP-LoneBinary-Min3-UpperT1-CubeStar-ExactTemplates.json; deterministic replay source companion .js and log. Finite templates only at b=7,8, plus 2-column append; tiny b=3..6 exact actual GF1009 minors.

## 1. Largest-axis grouped state and actual external assignments (b≥7)

Choose actual axis c=2b−1, core Y=Segre (2,3,b), W dim N0=6b, projective L=b+2, affine tangent S=b+3. At p=4b−3=2c−1, group actual coordinate-basis axis marks: one low group with one owner, j=2b−2 high groups with two owners each. Generic true core two tangent spaces direct (normalize opposite factorwise generic lines to coordinate corners, their tangent stars disjoint in order3), single tangent obvious. Remaining radial labels genuine generic simple spans, so each high normal block full with kernel κ=1 (2L+p=N0+1), low cokernel e=N0−p−L=b+1. Select t=b+1 active high groups. Other high groups count b−3, so 2b−6 actual owner labels outside active highs and low; choose exactly t of these as exterior, possible b≥7. Assign one exterior label z_a to each chosen high a. They remain genuine actual owner labels in unselected groups (fixed under selected high motions), not extra added points.

For every selected high a with its two actual owner pure points p_a,q_a, take factor pair independent in all three factors. Their binary cube is tensor product of the two-dimensional factor spans; every pure z_a whose each factor in corresponding pair span lies in T_{p_a}⊕T_{q_a}, because normalizing p_a=000,q_a=111 in cube, the two radius1 binary stars partition all eight corners. Thus unique literal decomposition z_a=z_{a,1}+z_{a,2} in actual direct tangent spaces, with each part the four respective corner terms in chosen cube bases. This is a true pure-point parameter family and fixed exterior assignments, not generic random subspaces. Parameter space of all selected owner pairs, low owner, unassigned simple labels, and independent projective factor combination coefficients of each z_a is irreducible (open in product of pure vector tuples with factor-pair independence, times product P¹ coefficient choices; local representatives suffice). Coordinate specialization with some combination coefficients zero allowed. All following finite nonempty opens are on this same family.

Remove all t exterior z labels, let P0 span p−t=3b−4 remaining actual radials, including both owner lines of selected highs, low radial, and b−7 unused other owner radials. For selected high a, T_a two full own tangents plus P0 has desired old dimension 5b (codim b): 2(b+3)+(3b−4−2)=5b, actual own radial overlap only. Low old D_low dimension 4b−2 = (b+3)+(3b−4−1). Quotient C0=W/D_low dimension2b+2=2t. Desired two open conditions:
(i) for every selected high, old high independent and other b exterior labels project independent modulo D_a, filling W; own z_a in its T_a;
(ii) all 2t vectors π z_{a,1},π z_{a,2} independent in actual C0 (π projection), equivalently all pairs πz_a,π z_{a,1}. We prove via separate coordinate witnesses on irreducible family, intersect opens.

## 2. Cross-batch exact coordinate witness for any selected high

Fix a, normalize its owners e_(0,0,0),e_(1,1,1). Their true full tangent stars are disjoint, union size2b+6. Complement size4b−6: in each C slice j≥2, four AB cell types (0,1),(0,2),(1,0),(1,2); C=0 only (1,2,0); C=1 only (0,2,1). Choose b disjoint triples (p_s,q_s,z_s) in this complement, one for each OTHER selected high. Within each triple owner corners p_s,q_s differ in ALL three axes, z_s is a third cube corner of their actual binary cube. Then choose b−6 remaining complement cells for low radial and b−7 unused other labels; all complement exactly filled. P0 and other exterior labels distinct coordinate basis elements outside target stars; old high rank5b and cross filling N0 exact. Target's own exterior z_a arbitrary cube point (not part of check). This proves condition (i) for that a as actual nonempty open.

Explicit triples:
- immutable JSON crossBase b=7,8, all checked exact.
- append two new regular C slices u=b,v=b+1 for b→b+2. Two triples
  p=(0,1,u), q=(1,2,v), z=(0,1,v);
  p=(0,2,u), q=(1,0,v), z=(1,0,u).
All six cells distinct and outside target stars, owners opposite, z third cube corner. Remaining two new complement cells become extra fillers (b−6 increases2). Thus parity base b7,8 and append cover every b≥7. No enumeration of unbounded family; exact fixed templates plus recursion. Finite a conditions simultaneously nonempty by irreducibility of common parameter family.

## 3. Low coordinate witness via unique arm monomial

Normalize lone low owner at e_(0,0,0), full tangent star size b+3. Complement size5b−3: regular C slices j≥1 have five AB other cells, C=0 only (1,1,0),(1,2,0). Need choose t=b+1 disjoint four-cell blocks (p,q,r,s) in complement: owners p,q opposite all axes; r obtained from p by changing exactly one factor f toward q (first nonradial cube-star arm); s from q by changing exactly one factor g toward p (second nonradial arm), require f≠g. These distinct t blocks occupy4b+4 cells; b−7 remaining complement cells assigned unused old simple radials. P0 plus low tangent star has exactly complement quotient basis the 2t residual cells r,s. Actual ranks as above.

Explicit templates:
- immutable JSON lowBase b7 (8 blocks, all32 complement cells) and b8 (9 blocks leaving 1 filler), checked exact.
- append two new regular slices u=b,v=b+1, blocks
  p=(0,1,u), q=(1,0,v), r=(1,1,u) f=A, s=(1,0,u) g=C;
  p=(0,2,u), q=(1,1,v), r=(1,2,u) f=A, s=(1,2,v) g=B.
Eight distinct cells outside low star, all opposite, different arm axes, leave two new fillers (increase b−7 by2). Covers every b≥7 from parity bases.

For each active high label a, use its independent factor combination variables x_{af0},x_{af1} with cube owners normalized relative to p=000 and q=111. Binary cube pure z coefficients are products of the three variables. π z_{a,1} support first star's three nonradial arms (p owner radial killed), π z_{a,2} support opposite star's three nonradial arms. In determinant of their 2t columns against 2t residual basis cells, choose the assigned r arm of first and s arm of second. Their product monomial within group a uniquely identifies the pair of arm axes because f≠g:
  factor f variables x_{af1}^2,
  factor g x_{ag0}^2,
  remaining factor product x_0 x_1.
Another ordered arm-axis choice yields same monomial only if both same f,g; f=g choices have all three factors balanced and cannot match. Variables independent across groups. Thus in full determinant, coefficient of product of assigned monomials unique, ±1 (distinct residual rows), no cancellation. Other groups or arms may share residual cells, harmless since monomial uniqueness. Therefore determinant polynomial genuinely nonzero, condition (ii) occurs on actual pure cube combination open. This proves true simultaneous low rank without assuming arbitrary label components independently chosen.

## 4. Actual relation and rank transfer

Intersect all cross conditions (i) and low (ii) in irreducible actual parameter family. Restored exterior labels radials independent modulo P0 (even projected into low C0); original low true cokernel C0/span{πz_a} dim t=e=b+1. For each active high, b other ext labels fill its old codim b; own z_a in its old tangent span T_a. Thus its actual unique κ1 relation comes from own exterior z_a against true own high tangent components (all other labels independent mod old); modulo own radial overlap, components exactly z_{a,1},z_{a,2}. Move only first owner of each active high along low's chosen-axis coordinate. Literal derivative on core tangent columns yields low transfer column π z_{a,1} modulo all low radials (added-axis simple radial columns stay fixed). These e columns independent by (ii). Exact Schur high-kernel-to-low-cokernel transfer fills low; selected high normal full ranks, low true grouped rank preserved. The local rank witness is nonempty open in unrestricted actual mark tuples: define selected normal ranks and motion-minors there; our special cube tuple witnesses nonzero. Intersect with unselected high normal full ranks (generic two true tangents + simple fill). No requirement that special cube tuple itself certify unselected groups, and no fictitious independent normal maps. Thus actual upper secant rank full for p=4b−3.

## 5. Small b=3,4,5,6 actual modular full rank

Run deterministic GF1009 Jacobian certificate companion source. For b=3..6, dims (2,3,b,2b−1), p=4b−3, seed 20261230+b, each point factor first coord1, remaining generated by 32-bit LCG. Use actual tangent columns all directions of first factor, and directions excluding coord0 in other three factors (exact pure affine tangent full span on chart). Matrix entries products of other marked coords, zero unless row coord matches variation. Modular elimination rank over GF1009 equal ambient:
 b3: p9, cols90, ambient90, rank90;
 b4: p13, cols169, ambient168, rank168;
 b5: p17, cols272, ambient270, rank270;
 b6: p21, cols399, ambient396, rank396.
Nonzero integer minor modulo prime proves actual complex rank. These tiny cases not extrapolated.

For b>3, adjacent lower p−1=4b−4 even, selecting binary axis grouped k=2b−2 actual three-core (3,b,2b−1) pure rank independent at inclusive/unbalanced elementary formula (r≤min(c,3b), r≤3b−(3+b−2)=2b−1), plus other k true simple radials => independent expected lower. b=3 odd p=9 perfect (matrix exact square rank90), implies both. Monotonic smaller/larger ranks. Thus all ranks in (2,3,b,2b−1), b≥3, expected.

## 6. Complete high-c min3 strip corollary with previous actual collision/0250

For a=3, M=3b,σ=b+2,M′=2b−2, b≥3. At c=M′ even critical grouped independent via same elementary rank. At c=M′+1=2b−1 this proof. At c=M′+2=2b, odd critical LOWER p=4b−3, k=M′=2b−2, r=2σ, e=2b+3,κ=b−3. b3 κ0 direct, b≥4 true pure high h=M′+1 inclusive (original unbalanced formula). Reduced (2,b−1,c−1) unbalanced at projected k−1, deficit Δ_low=2; k−2 deficit Δ_high=6. Selective collision lower all κ (previous accepted method). High cross simple count k−κ+2=b+3≥7 fills Δ_high, true pair R_i,R_i′ onto C0². Low true Hessian bad-conormal bound original (not refined α version): k≥a+b−2, δ=c+b−k−2=b, Bbad≤σ+δ+Δ_low−3=2b+1 (proof in prior complete classification §2). Actual simple m=h−κ=b+2, so Q-zero kernel eliminated and remaining reducible projective dimension≤b−1. Quotient coord space at greedy worst dim d=C0−2κ+2=3b−2(b−3)+2=b+8, d−1=b+7>b−1; no common factor by GCD-subspace criterion accepted low-min proof. Thus true same shared weighted pair repair lower; other adjacent even grouped pure inclusive. No overfull core or exceptional pencil at t2.

For c≥2b+1, actual base (2,3,b) satisfies 0250 scope m≥3,S≥5; threshold ceil(M′+M/(σ−1))=ceil(2b−2+3b/(b+1))=2b+1. Expected through c≤2M−σ=5b−2, beyond true exact unbalanced flatten rank formula z c+z min(σ,2M−z) with defective ranks as previous corrigendum. Hence conditional only on audited 0250 prior scope and independent audit of new t1 cube proof, complete classification of (2,3,b,c) for all b≥3,c≥2b−2. No claim c<2b−2. No new general nonbinary or global AOP theorem.