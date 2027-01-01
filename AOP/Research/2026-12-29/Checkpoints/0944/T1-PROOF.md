# Complete one-ordinary aligned (3,3,C) marked rank with C-direction auxiliaries

2027-01-01 JST. Completes actual t=1 marked classification for ALL three auxiliary counts in (3,3,C>=3), combined with prior w0 theorem. For w1, true imbalanced high-type row saturation to binary; balanced exact by finite type-residue blocks, respecting failures of unneeded extreme kernels. For w>=2 exact unconditional cell packing/rank caps.

## 1. Statement

t=1 ordinary in (3,3,C), C>=3. u A-aux,v B-aux,w C-aux, a=u+v,F=C−1,K=2C−2. For w=1:
- if u,v<K, exact corank (3+7F−3a)_+;
- if u>=K, remaining actual conormal that of binary (2,3,C), no ordinary, A-radial u+1, B-aux v, C-aux w=1. Use exact ALL binary-count rank; original rank9C minus binary corank. Symmetric if v>=K.
For w=2: corank (2+6F−3a)_+.
For w=3: corank (1+5F−3a)_+.
For w=4: corank (4F−3a)_+.
For w>=5: r=(8−w)_+, corank (rF−min(3,r)a)_+.
w0 prior t1 all counts exact. No blanket raw expected for marked high imbalances.

## 2. Actual ordinary/C constraints and high type reduction

Align single ordinary factors to e1,e1,z0 basis. Every matrix slice coefficient M11 zero. Own slice row/col1 zero, leaves 2×2 dim4; F free slices common R0={M11=0}, dim8. One C-direction aux fixed x,y imposes scalar x^T M(z)y=0 for all z, so each slice cut by a pure matrix test. Generic w such tests rank min(w,dim) on each subspace by pure pairs span dual, intersect finite rank opens (actual shared test factors). Own slice dim (4−w)_+, free R_w dim (8−w)_+=r. 
For w1 and u>=K, actual first A-row killed: before C-test row1 coefficients only col2/3 over C coords except own slice (row zero there), dim2(C−1)=K. Its A-direction pure y,z scalar constraints alone generically span its dual for u>=K. This is nonempty row-saturation open ignoring C-tests; after row1 killed true remaining A' dim2 conormal. Original ordinary C and B arms automatic, ordinary A-arm is one actual A'-radial pure mark at y0,z0. Other A aux u radial, B aux v (projected x generic), C aux w (projected x generic, y fixed actual generic) exactly unchanged types in A'. The fixed one ordinary projected pure pair is generic-normal-form via GL(B,C), so exact small binary rank nonempty open in remaining actual parameters, intersect row-saturation. No extra rank assumption. Swap A/B for v high.

## 3. w>=5 and w4

If w>=5 then r<=3. Actual C-test coordinate witness leaves r entries of an offdiagonal derangement support (distinct rows/cols), kills other entries of R0 by independent pure coordinate tests, possible all desired cells not M11. Generic A/B contraction injective on this residual basis (each test coordinate nonzero), nonempty rank-open, intersect own slice-kill open. Distinct free coords up to F, rank r per AB mark, upper achieved; append. r0 full.
For w4, own slice killed, free R_4 dim4. Fixed bounded f1,2,3 physical kernels, all28 ordered A/B patterns: common4 C-tests across f slices, first f AB basis-coordinate marks, then one further actual AB mark. Rank 4f common C test, prefix7f full rows, final full8f, hence f initial each3 and last f. Group free slices in triples and last f1/2, choose same C-test factors in rank-open intersection (each individual kernel proves nonempty open in these SAME factors + its local AB supports). Order first F initial aux then one extra each triple then last partial, every prefix full3 except saturation remainder. Any actual types assign (all patterns), unused conceptual marks not applied. True rank gain min(3a,4F). 

## 4. w2/3 symbolic triple free blocks and residual

Prior ordinary+C residual D=(4−w)+(8−w)F. Choose f0∈{1,2,3} congruent F mod3 and <=F; remaining free slices triples. Each free triple has dim3(8−w) before AB and true full rank with 8−w AB marks (ANY split A-count0..8−w), stored physical kernels (all types). Common w C-test rows independent included, total matrix square full, every AB prefix3. 
Reserve block own actual ordinary slice plus f0 free; D_res=(4−w)+(8−w)f0, s_res=ceil(D_res/3). Stored all A/B count splits true full and both last-A/last-B removal (when present) leave exactly 3(s_res−1) independent AB rows modulo common C. Thus rank gain min(3a,D) follows: fill completed triples, reserve, assign any direction counts; if a below saturation conceptual add missing marks, choose one added type in reserve (all splits valid, swap labels if needed), remove it via verified deletion, all remaining constraint rows independent, delete others as desired. If above saturation append. Same common C-tests actual opens intersect across all blocks; all AB supports on respective C slabs, no invented subspaces. 

## 5. w1 balanced types only (both u,v<K)

Prior residual D=3+7F=7C−4. a_*=ceil(D/3), both u,v<=K−1=2C−3. For C>=3, 2(K−1)>=a_*; below saturation can conceptually extend within bounds, above choose subset. Need saturation and either-type deletion to independent prefix.
For C>=4 choose f0∈{3,4,5} congruent F mod3, <=F; remaining b=(F−f0)/3 triples. Each free triple residual dim21; actual 7 AB marks full for A-count 1..6 (both types present), rank exact finite seeds; do NOT infer extreme all-A/all-B rank (diagnostics failed there, irrelevant). Thus b blocks A total any integer [b,6b]. Reserve ordinary+f0 free residual D_res=3+7f0, s0=ceil(D_res/3), a_*=7b+s0. Its exact balanced A-count interval [s0−2f0+1,2f0−1] (f0=3:3..5; f0=4:4..7; f0=5:4..9). Every such kernel actual full matrix rank and either last-A/last-B deletion independent. 
Global allowed saturation range since C=1+f0+3b is [a_*−(2C−3),2C−3]=[b+s0−2f0+1,6b+2f0−1], EXACT sum of free-block and reserve intervals, so arbitrary balanced counts distribute. Both types present in each reserve kernel. If a below a_*, conceptually extend counts within K−1; remove one added type from reserve using verified deletion, then remaining constraints all independent; delete others to meet actual original counts. Above saturation choose subset. All complete triple blocks square full, actual common C-test polynomial rank opens compatible. 
C=3 balanced both<=3, saturation a_*=6 occurs only u=v=3; fixed reserve f0=2 actual full and both deletion prefixes independent. Subsets cover smaller counts. 
Thus balanced w1 expected after C-test, rank gain min(3a,D). Extreme high u/v covered exact binary reduction, no reliance on failed bounded test cases. 

## 6. Evidence / scope

Stored exact finite-cell inputs for used kernels only, independent verifier reconstructs literal coefficient cells (M11 excluded, at own slice row/col1 excluded), each common C test x^T H(z)y per slice, each AB aux literal M(z)y or x^T M(z). Exact GF1009 full/prefix/deletions (integer minors). Additional diagnostic file preserves all exploratory failed extreme-type kernels, not a proof of defect. Only successful kernels listed as consumed by theorem; symbolic high-type reduction handles excluded counts. 
Previous t1 w0 source SHA8e1f7ea0170b31e90ee4e468e634a076e430bb7f9ea1574864e65f3f477edb1a, all binary marked source SHA1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a and singleton supplement source SHA c9d7ba1529c8939761a93b5d59aec7b0619f8df2b42a7ed426bf7965e9658c26. No all-original-AOP or t>=5/general arbitrary min claim; no H3/Lean. Independent audit requested.

