# Two missing small ternary middle-owner counts: full exact arbitrary C, with six bounded residue witnesses

2027-01-01 JST. Extends actual accepted CP0935 middle rank perturbation at (B,t)=(5,7) and (6,8). No other t>B gate is asserted. All six necessary small head residue witnesses are fixed and exact; neither previous 45 kernels nor original unbounded shapes rerun. An independent review is requested.

## 1. Statement

For format (3,B,C), where (B,t) is (5,7) or (6,8), C≥t, and u arbitrary nonnegative, consider t ordinary true tangent points and u first-direction auxiliary pure-core fibers with zero other aux. Then the actual generic affine span rank is
 min(3BC, t(B+C+1)+3u).
In particular this removes the two omitted q=3 subfamilies of PROOF SHA dcda24b23ffbabb4437ba3a87531e9dc74809ad9afc255065e512ed3f2c62354: all three-factor perfect sorted A≥3, ell=AB/(A+B+C−2)≥1, reduced denominator q≤3 become ordinary all-rank expected (from the exact consumption in §6). The claim is mathematical, not Lean or unrestricted AOP.

## 2. Actual augmented conormal chart, not independent formal variables

Write d=2, s=B−2 in {3,4}, t=s+4, Q=C−t. Use precisely the literal common-coordinate CP0935 chart: s singleton B basis rows with one owner each, d doubled B basis rows with two actual ordinary labels a_r,b_r; all t ordinary C labels occupy distinct C coordinate vectors. Choose actual first vectors x_l with any three independent, and fixed singleton owner i0=0. Perturb y_{b_r}=e_r+ε e_{i0}, leaving other actual marks unchanged. Then at nonzero ε the following two extra equations are genuinely implied by actual ordinary tangent conormal:
 x_{b_r}^T H(z_{a_r}) e_{i0}=0,
 x_{a_r}^T H(z_{b_r}) e_{i0}=0.
Indeed first own A-arm at z_a kills H(z_a)e_r, b owner's C-arm at z_a evaluated on e_r+ε e_i0 yields first; second own A-arm H(z_b)(e_r+ε e_i0)=0 and a owner's C-arm at z_b yields second. Append these actual rows, which for ε≠0 do not change true solution, and specialize the augmented polynomial matrix at ε=0.

Use CP0935 §3 exact independent variables on this augmented chart:
- each singleton head row i and head column j has scalar in x_i^perp∩x_j^perp, except diagonal zero and row i0 zero on every doubled-owner head column;
- all doubled rows zero in all head columns;
- each free C-column has s singleton planes W_i=x_i^perp (dimension2 each), two doubled-row lines L_r=x_{a_r}^perp∩x_{b_r}^perp (dimension1 each).
This follows by the ordinary C-arm row constraints, B-arm column scalar contractions, A-arm zero at own cells, the additional rows precisely killing 2d cells. Each row/column basis cell independent after these constraints. Every L_r⊕W_i is the full 3-dimensional A* by independence of the three distinct x labels. Any distinct three singleton W_i have zero intersection by the same independence.

The resulting dimension is
 D=(s−1)t+Q(2s+2)=3BC−t(B+C+1).
For additional actual pure marks (y,z) impose only the true radial contraction H(y,z)=0 (3 equations), unchanged throughout ε. It suffices to exhibit ordered true pure marks with rank increment3 until final partial saturation on this augmented ε=0 chart. Their nonzero minors then persist for some ε≠0, where the extra rows are implied by ordinary tangent constraints, hence true rank lower. Universal raw/ambient upper matches.

## 3. All complete groups of three free C columns: exact symbolic elimination

Partition Q free columns into disjoint groups of three and q0=Q mod3 final columns. Each group has 3(2s+2) actual conormal variables; we now eliminate all with 2s+2 actual pure radial marks of rank3 each. All marks in this step have C support only within the stated free group, no head support.

**Common first step:** at each of these three columns choose any two distinct singleton rows, one for each doubled row. On each paired row set use y=e_i+e_r,z=e_free. Equation v_i+v_r=0 for v_i∈W_i,v_r∈L_r is injective because W_i⊕L_r=A*, killing both cells completely with 3 independent equations. This costs 2 marks per column, 6 total, and kills every doubled cell. The choices of which two singleton rows are consumed are freely made per column. All other singleton cells remain independent.

**s=3:** choose distinct omitted singleton rows in the three columns, so after the common step exactly one plane remains per column, at three different rows i1,i2,i3. Denote their vector variables v1,v2,v3. Take y=e_i1+e_i2+e_i3; take two z vectors on the free column triple with coefficients (1,1,1) and (λ1,λ2,λ3), pairwise distinct λ (e.g. 1,2,3). Every cross cell is zero already because only the three selected cells survive. The two actual pure radial equations are Σv_i=0 and Σλ_i v_i=0. Their scalar coefficient matrix has 1-dimensional kernel with all three entries nonzero. Consequently v_i=μ_i v for a common v lying in W_i1∩W_i2∩W_i3=0. Both marks kill all six remaining variables, with rank3 each because the combined six equations are independent. Total 8 marks, correct 24 dimension.

**s=4:** name the four singleton rows A,B,C,D (these letters are row names only). Choose the omitted pair {A,B} in column1 and column3, and {C,D} in column2. The common step consumes the complementary pair at each column. Exactly six planes survive, variables A1,B1,A3,B3,C2,D2. Take four actual pure pair marks:
 (e_A+e_C,e_1+e_2),
 (e_A+e_D,e_3+e_2),
 (e_B+e_D,e_1+e_2),
 (e_B+e_C,e_3+e_2).
All crossed variables outside the displayed six are already zero, so these equations are
 A1+C2=0, A3+D2=0, B1+D2=0, B3+C2=0.
Then C2∈W_A∩W_B∩W_C=0 and D2∈W_A∩W_B∩W_D=0. All remaining six plane variables vanish. Thus four true marks impose 12 independent equations, each mark increments rank3. Total 10 marks, correct 30 dimension.

Every mark is a literal physical y,z pure pair on the appropriate row and free-coordinate support. All equations concern only their completed free group. The six common pairing marks kill independent disjoint cell subspaces (each sum is an isomorphism); afterward the other marks form a full-rank restriction to the surviving cells, so all marks together have full quotient rank and every prefix increments3. Repeat any number of disjoint groups with the same owner x labels, no additional genericity besides every-three independence.

## 4. Six finite residue kernels and full independent raw replay

After all completed groups, the only variables left are the full head variables and q0 free columns, as in chart §2. In particular no elimination of any head or q0 variable has occurred. Set small kernel dimension D0=(s−1)t+q0(2s+2). These are exactly six bounded cases:
|s,d,q0|D0|full3 prefix rank|full final rank|
|---|---:|---:|---:|
|3,2,0|14|12|14|
|3,2,1|22|21|22|
|3,2,2|30|30|30|
|4,2,0|24|24|24|
|4,2,1|34|33|34|
|4,2,2|44|42|44|

Actual integer owner vectors x and radial y,z coefficient lists (all ordinary x labels, all physical pair labels) fixed in witnesses.json. Only necessary six types generated, one successful deterministic fixed seed each. Build actual residual conormal basis vectors x_i×x_j or the two independent vectors (-x_i1,x_i0,0), (-x_i2,0,x_i0) for each singleton free plane, and cross(x_a,x_b) for each doubled free line. For every mark the component equation is exactly y_i*z_j times the corresponding basis component, not arbitrary independent scalar coefficients. generate.py generated and checked all six via Python elimination over GF1009. Independent verifier verify.mjs reconstructs literal variables/matrices from only frozen input labels, checks types, dimensions, and exact rank by independent modular Gaussian elimination. Verified all six, raw.jsonl includes every reconstructed integer matrix and pivot indices, prefix and full ranks, verification.log records exit0 and 168 total kernel variables. Conormal bases independent on the nonempty open where each x_i0 nonzero and all appropriate cross products nonzero; nonzero modular minors imply integer/characteristic-zero polynomial determinants nonzero. Thus each residue witness establishes nonempty rank-open on the original actual owner x labels and fixed radial parameters. Intersect with every-three independence open (nonempty), so the same physical x labels satisfy completed groups §3 and the residue ranks simultaneously. No incompatible chart replacement. Distinct free-group marks have support disjoint from residue; choose residue marks on head and final q0 columns only.

For arbitrary u use concatenation of all full3 marks for completed free groups, then fixed head/residue witness prefix. The residue's independent rows through 3 floor(D0/3), and exact full rank at its final possible partial mark, imply all u have remaining conormal max(0,D−3u), adding arbitrary marks after saturation. All source polynomials and rank-open argument are valid for actual marked input tuple.

## 5. Transfer back to actual generic rank

As in §2, at ε≠0 augmented rows are actual linear consequences of original tangent conormal. The exact rank lower minor at ε=0 remains nonzero for generic ε (its polynomial is not identically zero). Thus the actual unperturbed choice of generic variables in unrestricted parameter product admits at least rank 3BC−max(0,D−3u), equal to min(3BC,t(B+C+1)+3u). Since t ordinary tangents and u radial fibers give universal upper ≤ this raw/ambient expression, equality follows. Nonempty rank-open on the true marked product ensures exact generic rank. No extrapolation to other t, or other auxiliary directions.

## 6. Ordinary endpoint consumer

Previous denominator-at-most-three source SHA dcda24b23ffbabb4437ba3a87531e9dc74809ad9afc255065e512ed3f2c62354 covers q1/q2 and every q3 except (A,B,C)=(5,7m,8m−3) with m divisible3,m≥3, and (6,4m,5m−4) with m≡2 mod3,m≥4. Its two omitted cases have t3=7 or8 respectively; in each width3 slab local actual marked profile (3,A,B;t3;R−t3,0,0) satisfies (A,t3)=(5,7) or (6,8) and B≥t3 by previous exact arithmetic. Current theorem fills every such local slab exactly because t3(A+B+1)+3(R−t3)=3AB. Same common slab parameter product and true finite rank-open intersection, total R*dimension=ABC, ordinary monotonic removal/extension. Combined result for all 3≤A≤B≤C with perfect R=ABC/(A+B+C−2) integer and ell=AB/(A+B+C−2)≥1 whose reduced denominator is at most3: ordinary all-ranks exact, no omitted families. No claim on ell<1 or q>3 or nonperfect.

## 7. Dependency and replay locks

CP0935 actual perturbation source /tmp/aop-ternary-middle-ordinary-perturbation-20270101.ncrOnV/PROOF.md SHA5cb5bb4df12baa3fd0344e60068f77005cacd633d431f29798a808785dd3e8d7 with clarification /tmp/aop-ternary-middle-perturb-clarification-20270101.2tCxlG/ADDENDUM.md SHA81988f051356ede33e50461bfe5462e6832f78f97cd0d327797411c687f76364; earlier gate only d∈{1,2},s≥d+3 or d≥3,s≥3. Present proof uses its actual chart and rank-transfer proof, not prior packing assumption outside gate. Current six fixed head kernels independent of prior 45. Denominator-at-most-three source /tmp/aop-perfect-threefactor-denominator23-20270101.c2f2LC/PROOF.md SHA dcda24b23ffbabb4437ba3a87531e9dc74809ad9afc255065e512ed3f2c62354 (peer PASS announced). Exact replay command node verify.mjs witnesses.json > raw.replay.jsonl && cmp raw.jsonl raw.replay.jsonl. Only original six fixed input kernels, no regeneration/search needed. Separate immutable SHA manifest. Independent peer math and raw reconstruction review requested.
