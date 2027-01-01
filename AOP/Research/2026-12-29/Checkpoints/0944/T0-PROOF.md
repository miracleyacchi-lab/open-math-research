# Complete no-ordinary (3,3,C≥3) marked rank with all three auxiliary directions

2027-01-01 JST. Actual complete t=0 marked classification for all aux counts in (3,3,C≥3), combining prior w0 two-aux formula. Balanced w1/2 type counts exact by bounded common-C kernels, extreme high types exact by true dimension reduction. No universal marked/AOP completeness claim.

## 1. The theorem

t=0, vector format (3,3,C), C>=3; u A-direction, v B-direction, w C-direction actual auxiliary fibers. Let a=u+v.
For w=1 or2:
- if u,v<2C, exact rank min(9C, w C+3a), i.e. true corank ((9−w)C−3a)_+.
- if u>=2C, exact remaining conormal equals smaller format (3−w,3,C), no ordinary, u radial of first direction, v B-fibers, zero C-fibers. For w1 smaller binary exact all counts; w2 matrix corank (3(C−v)_+−u)_+. Original rank9C minus smaller actual corank. Symmetric if v>=2C. These high-type cases may genuinely defect.
For w=3,4: true corank ((9−w)C−3a)_+.
For w=5: true corank (4C−3a)_+.
For w>=6: r=(9−w)_+, true corank (rC−min(3,r)a)_+.
w0 prior exact two-aux all counts. C<=2 previous binary/matrix leaves. 

## 2. Actual common C-test conormal and high-type dimension reduction

No ordinary initial constraints: each slice full 3×3 matrix. Actual C-direction aux fixes x,y and imposes scalar x^T H(z)y=0 for all C z. Generic w pure matrix tests independent until total9 (pure pairs span dual), so common coefficient subspace R_w dimension (9−w)_+. Conormal R_w⊗C^*. Actual A/B aux eval each rank at most min(3,dim R_w).
For w1/2 high u>=2C, instead first impose A-direction aux actual pure (y,z) fibers. Conormal turns into A^*⊗R_y where R_y⊂B^*⊗C^* annihilates u actual generic pure products. For each actual C aux label j fixed y_j, eval_yj:R_y→C^* injective generically: its kernel factors via (B/<y_j>)⊗C dimension2C, on which u>=2C projected actual pure products span full generically (condition y_j fixed independently). All these generic conditions simultaneous nonempty open. Hence C aux scalar condition at x_j,y_j for ALL z forces H(x_j,−)=0 in R_y (not merely scalar eval), and H factors on residual A/<span{x_j}> dim3−w. The actual u A-radial marks still there, v B-aux split vector x projects generically (other labels independent), no remaining C constraints beyond this quotient. Thus exact smaller actual binary or matrix problem on nonempty generic core/owner rank opens. This is a real dimension reduction, not counting each C aux independently after projection; generic x_j span w (w1,2). Smaller-field exact binary/matrix evaluator supplies true conormal. Symmetric high v. Does not assume generic alignment with R_y; injectivity from actual pure projection argument.

## 3. w>=6 cap / w5 initial+last kernels

w>=6 r<=3. Witness choose coordinate-entry pure C tests killing all 3×3 matrix cells apart from r selected entries in a permutation support (distinct rows/cols). Generic A/B contraction injective on that subspace (nonzero test coordinates); actual rank-open in common C factors, intersect generic full rank. Distinct free C coordinates for up to C aux, each adds r, append, meet upper.
w5 R_w dim4. For groups f=1,2,3 of C coords, five actual common C-test pairs applied all f slices, then f initial AB actual aux one per coordinate, then one extra actual AB aux. All 28 ordered direction patterns fixed actual kernels, rank5f common C rows, rank8f after initial, full9f finally. Thus first all C coordinate aux add3 each, then one extra per triple, final f1/2 rank, exact min(3a,4C). Actual block C-test labels SHARED; each witness proves common nonempty polynomial open in same global C-test factors and local AB data, intersect all. No separate incompatible C-test choices. 

## 4. w1/2 balanced saturation and w3/4 packing by true bounded kernels

For w1/2 with u,v<2C, let a_*=ceil((9−w)C/3). 2(2C−1)>=a_* (C>=3); can conceptually extend/subset to balanced saturation type counts inside <=2C−1 each. Choose reserve f0∈{3,4,5}, f0≡C mod3 and <=C; remaining b triples. Free triple residual after actual w shared C-tests dim3(9−w), need P=9−w AB marks. Stored exact physical kernels:
- w1 P8, all type splits A-count2..6 verified (unneeded extreme diagnostic failures not proof of defect);
- w2 P7, A-count1..6 verified.
Total free-block A-count covers complete interval [2b,6b] or [b,6b] by sum consecutive counts. Reserve f0 dims after C-tests D_res=(9−w)f0, s0=ceil(D_res/3), all balanced residual counts A∈[s0−2f0+1,2f0−1] verified full and both type deletion independent prefix. This interval nonempty for f0=3,4,5. Global balanced saturation A bounds [a_*−(2C−1),2C−1] equal free-block + reserve intervals exactly because C=3b+f0, a_*=P b+s0. Hence any such actual counts allocable. All complete free blocks square full rows; reserve full with either last-type deletion independently verified. If a<a_* conceptual extend within bounds; remove one conceptual additional type from reserve (both types present) => independent residual rows, remaining all actual constraints independent modulo common C rows; then delete all other conceptual added labels as required. If above saturation select subset. Thus actual rank min(9C,wC+3a) in balanced regime.
For w3, r6, use reserve f0∈{3,4,5}, other triples. Every free triple needs6 AB marks; all type count splits actual verified, all reserve type counts verified full and last-A/B deletion prefix. For w4, r5, choose reserve f0∈{1,2,3}, same proof with5 marks/free triple and all type count splits. No type restriction. 
All exact physical block matrices reconstruct from literal full 3×3 entry variables per C coord, common w scalar C rows at each coord, actual AB M(z)y or x^T M(z) contraction rows. Each group uses actual C-coordinate support; common C-test x,y labels shared globally, local kernel witness proves rank open in shared factors and block variables, finite intersection makes same C-tests work simultaneously. No independence assumed between blocks' common factors. All consumed bounded kernels verified; failed exploratory diagnostics retained separately NOT proof of defect; high-type reduction and balanced arithmetic exclude them. 

## 5. Evidence and scope

Stored successful finite kernels covering exact used counts, independent reconstruction GF1009 ranks incl both-type deletion prefixes; diagnostic file separately includes unconsumed attempts. No arbitrary format enumeration. Source exact ALL binary marked rank SHA1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a plus singleton supplement SHA c9d7ba1529c8939761a93b5d59aec7b0619f8df2b42a7ed426bf7965e9658c26; exact matrix leaf SHA053c69bc8618e6fc821d7d6183c1def5c1deb4d8329c6501207293c2b4d3b600; t0 w0 prior complete SHA203c79dab294c6a72731b06575f389ce50ff76f9d95fe9053b206e39e729670a. No H3/Lean, no all-format AOP claim. Independent audit requested.

