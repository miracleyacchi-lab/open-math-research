# Complete exact three-ordinary marked (3,3,C), arbitrary A/B auxiliary counts

2027-01-01 JST. Actual rank classification for all vector formats (3,3,C), C>=3, t=3 ordinary full tangents, u A-direction and v B-direction auxiliary fibers, w=0. Finite tiny genuine cell kernels for arbitrary C, and explicit exact marked defect at C3,mixed2. No all-AOP completeness claim.

## 1. Exact theorem and physical ordinary chart

Put a=u+v. For C>=4 generic rank exactly min(9C,3(C+4)+3a). For C=3:
- a=0 rank21, a=1 rank24;
- a=2 and u=v=1 true rank26, exact corank1;
- a=2 same type or a>=3 rank27.
C3 special is an actual marked defect, not generic raw count. 
Generic three ordinary x,y independently span A,B; independent GL align both to e1,e2,e3. Their C factors independent (C>=3), choose z_i first3 C basis. True ordinary conormal H(z) matrix:
- for every slice, diagonal matrix coefficients zero (C-arms);
- ordinary slice i with row and col i zero too, leaving exactly two offdiag scalar cells on remaining two indices;
- each free slice full offdiagonal matrix R0 dim6.
All slice variables independent actual constraints. D0=6+6(C−3)=6C−12, no-radial raw expected ordinary rank. An A-direction aux at actual pure core y,z imposes H(z)y=0, B-direction at x,z imposes x^T H(z)=0, exactly three physical contraction rows. 

## 2. Fixed finite physical kernels for arbitrary C≥4

Free block of EXACTLY three free C coordinates, no ordinary slices. Conormal 3 copies R0 dim18. For all 7 possible splits (A-count0..6,B-count6−A), six actual aux marks supported in this 3-coordinate block give full18 evaluation matrix; exact integer determinant witnesses stored. (All marks of given type physically independent factors.) Full rank means any subset of rows independent, hence any prefix or type ordering, each consumed actual aux mark rank3 until block killed.
Residual block of three actual ordinary slices plus f0∈{1,2,3} free slices. D=6(f0+1) dimensions. For every possible split A-count from0..2(f0+1) and rest B (5,7,9 patterns respectively), stored actual aux factors give exact full rank D over integer evaluation, all prefixes rank3. Fixed verification reconstructs each literal matrix from cell coordinates and actual test vectors/C coefficients; checks determinant nonzero and GF1009 rank. This is entire finite kernel set, not sampling original large shapes.
For arbitrary C>=4 choose f0∈{1,2,3} congruent C−3 mod3 and <=C−3. Partition other free coordinates into triples, each supported only its own slices. Exactly fill each such block with six actual aux marks of its assigned types using kernel witnesses. Remaining three ordinary + f0 free slices filled with residual block witness of 2(f0+1) actual labels. These blocks are independent actual conormal coordinates; no cross-support between blocks, same aligned ordinary frame already fixed in all. Each full block can use any type counts; for requested total a below saturation assign labels to a prefix across completed blocks (in partially used block choose arbitrary unused conceptual types to complete its witness, then keep only requested marks; full row independence implies every prefix). More than saturation append arbitrary. Thus one physical ordered list rank3 per aux until full, giving stated exact expected for all a. No need compatible separate generic owner x values (ordinary frame fixed, aux factors local supports). 

## 3. Exact C=3, a=2 mixed marked defect

Before aux 6 variables: M1 has only entries a_23,a_32; M2 a_13,a_31; M3 a_12,a_21, row/col numbered1..3. A aux at (y,z) constraints (3 rows):
  z2 a13 y3+z3 a12 y2=0,
  z1 a23 y3+z3 a21 y1=0,
  z1 a32 y2+z2 a31 y1=0.
B aux at (x,w) constraints:
  w2 a31 x3+w3 a21 x2=0,
  w1 a32 x3+w3 a12 x1=0,
  w1 a23 x2+w2 a13 x1=0.
Coefficient support bipartite cycle length6 (each variable appears in one A row and one B row). Determinant consists of exactly two nonzero support permutations (two alternating perfect matchings), each product contains x1x2x3 y1y2y3 z1z2z3 w1w2w3, signs opposite since matchings differ by 6-cycle (odd permutation). Thus determinant identically zero, regardless actual factors, rank at most5 on generic ordinary aligned chart, hence true overall rank<=26. Stored mixed fixed actual witness rank5 mod1009, guarantees lower26 characteristic0. Exact corank1, not just unsolved.
For same-type a2, stored 6×6 physical determinant nonzero (one each A/A and B/B) gives full27. For a1 generic full3 contribution (first mark from same-type full witness). For a>=3 one type has at least2 labels, their saturation suffices; append rest, full. a0 already rank21. No additional raw-only assumption. 
Scope t=3,w0,C>=3 only, no t<=2 or C<3 generalization; prior known marked (3,3,3;s3;0,1,1) is factor-permuted same mixed defect. No H3/Lean, no arbitrary marked completeness. Independent math and finite exact certificate audit requested.

