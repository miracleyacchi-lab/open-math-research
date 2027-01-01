# Complete three-ordinary aligned (3,3,C) marked rank with C-direction auxiliaries

2027-01-01 JST. Completes actual t=3 marked classification for ALL auxiliary directions and counts in (3,3,C>=3), combining prior w0 theorem. Elementary contraction ranks for high C-aux and fixed 77 bounded physical kernels for w1,w2. No general marked/AOP completeness claim.

## 1. Theorem

Format (3,3,C), C>=3,t=3 ordinary, actual u A-direction, v B-direction, w C-direction auxiliary fibers. Let a=u+v,F=C−3.
For C>=4:
- w=1: true conormal dim (3+5F−3a)_+.
- w=2: true conormal dim (4F−3a)_+.
- w>=3: r=(6−w)_+, true conormal dim (r F−min(3,r)a)_+.
For C=3: w1,a0 true conormal3 (rank24); w1,a1 corank1 (rank26, known mixed-type marked defect); w1,a>=2 or w>=2 full27. w0 prior complete t3 result (C>=4 raw expected; C3 mixed A1+B1 exact26). Thus all aux types/counts exact actual ranks for t3. 

## 2. Actual ordinary/C-aux chart and w>=3

Align three generic ordinary A,B factors to same basis e_i by GL, C z_i independent first3 basis. Ordinary conormal as prior t3 theorem: each first3 ordinary slice zero diagonal and row/col i, two offdiag scalars; each free slice R0 full offdiag matrices dim6. C-direction aux at actual fixed x,y imposes scalar linear x^T H(z)y=0 for ALL z separately per slice. On each ordinary slice two-dimensional space, generic w pure matrix tests rank min(w,2) (pure tests span dual), simultaneous across slices and free R0 (rank min(w,6)); same physical x,y labels. Thus w1 leaves 3 ordinary scalar modes and R_1 dim5 per free; w>=2 kills all ordinary and leaves common R_w dim r=(6−w)_+ per free. 
For w>=3, r<=3. Generic contraction of R_w by an actual vector can have rank r: witness choose three C-aux coordinate pure tests on one of two offdiag three-cycle supports, leaving the other 3-cell permutation/derangement support (distinct rows and cols); for w4/5 further kill cells, for w>=6 none. For a test vector with all relevant coords nonzero, both A/B contraction on remaining cell basis produce independent distinct output coordinates. This is a nonempty actual rank-open for common C-aux inputs, not requiring ordinary killed in that special seed; intersect independently nonempty generic ordinary-kill and eval-rank opens. Therefore assign A/B aux to distinct free C coords up to F, rank r each (any type), append after saturation, exact generic upper min(r a,rF). 

## 3. w2, common-C actual 28 bounded kernels

Free R_2 dim4, ordinary killed. For f∈{1,2,3} free coordinate group, two common actual C-aux tests x_l^T M(z)y_l, each imposes one scalar on each of f slices (2f rows), followed by f initial A/B aux one per basis coord, then one final extra with arbitrary C coefficients in group. For ALL 2^(f+1) direction patterns (4+8+16=28), fixed actual integer factor kernels certify:
   true C-tests rank2f, prefix (2f+3f)=5f full rows, full evaluation rank6f.
Thus actual first f AB labels rank3 each, last f scalar rank (3 for full triple,1/2 last). Partition free slices into triples and final f1/2. Order first F initial then extra one per triple then last residual f if any. Every actual requested a prefix rank3 except final. C-tests shared across ALL groups: each block witness gives nonempty rank-minor open in SAME common C-test factors and its own block aux factors (each separate x,y seed not fixed simultaneously). Intersect with ordinary kill open, finite, gives common point. Completed blocks have independent slice coordinates. Upper min(3a,4F) attained, no arbitrary independent matrix row assumption. 

## 4. w1, complete finite-residue reduction when C≥4

Now F>=1, each ordinary slice residual scalar after one common C-test, each free slice R_1 dim5. Total before AB D=3+5F. Reserve f0∈{1,2,3} congruent F mod3, f0<=F, rest free triples. 
For each free triple, actual common C-test plus 3 initial A/B basis aux and 2 extra supported in triple, all 32 ordered direction patterns of 5 AB labels have literal matrix rank18 full (first 3 scalar C rows +15 AB rows independent). In particular each AB mark rank3 after C-test; true kernel covers any actual type allocation for that group. 
Reserve group includes three actual ordinary slices plus f0 free slices. Initial ordinary+free variables =6+6 f0 before C-test; C-test gives one row per slice (3+f0), remaining D_res=3+5f0. To saturate need s_res=ceil(D_res/3) AB labels (f0 1,2,3 ->3,5,6). For all type counts A=0..s_res/B rest (4+6+7=17 exact kernels), stored actual common C-test factors and AB tests give:
  base C-test rows independent, full matrix rank D_base=(6+6f0);
  deletion of last A label IF present, or last B label IF present, leaves rank exactly (3+f0)+3(s_res−1).
This last property ensures independent prefix even when full saturation has final1/2 and either type of conceptual extra label must be omitted.
Assign physical aux to free blocks (5 per completed triple) and reserve (s_res) for global total ceil(D/3). Every direction pattern possible, no type count restrictions. If actual count smaller, extend with conceptual unused labels of arbitrary type to that total, and ensure at least one added type allocated to reserve (all type allocations allowed; exchange same-count blocks if necessary). Remove one such conceptual added type from reserve using tested last-of-type deletion; now all actual remaining rows independent because completed free blocks square full and reserve remaining full row-rank. Remove other conceptual extra labels arbitrarily. This gives actual rank3 per used AB mark. If no unused labels (saturation), full, append beyond. 
All finite kernel conditions nonempty polynomial opens in SAME shared one C-test factors and local AB factors; intersect across free blocks and residual, plus rank of ordinary C scalar cuts and free R_1. The actual residual matrices are literal coordinate cells of aligned ordinary frame, no independent cross-block constraints. Thus true rank matches upper D−3a truncated. 

## 5. Small C3

F=0,w1 leaves exactly one variable each of 3 ordinary skew/offdiag slices, dim3, so a0 rank24. w1,a1 is mixed pair of aux of two different directions; by permutation equivalent to previous t3 C3 A1+B1 exact corank1 proof (six-cycle true determinant cancellation and actual rank5), rank26. With any one further aux, nonzero remaining conormal has nonzero contraction on a generic physical fiber, so full27; any w>=2 already kills all three ordinary 2D slices. w0 prior exact. 

## 6. Physical finite witness reconstruction and source locks

Free compact models t3 ordinary chart: every matrix slice offdiag coordinate variables; include ordinary slices only in reserve models, where its own row/col zero. C test rows x^T M y for each slice; AB rows actual M(z)y or x^T M(z). Input records actual common C x,y factors and AB test/C coefficients; verification rebuilds exact finite-field matrices from them. 77 fixed kernels (28 w2 free,32 w1 free triples,17 w1 residual), exact rank/prefix/deletion conditions above; no original shape sweep. 
Prior t3 complete w0 source SHA b688baddc0efd7b027c7b690dd2b600c04ae0f13d800977d30da2b68d6deb7e0. Analogous t4 all-aux source separate. All C-test rank claims physical, shared opens explicitly. No arbitrary t>4 or original AOP completeness; no H3/Lean. Independent audit requested.

