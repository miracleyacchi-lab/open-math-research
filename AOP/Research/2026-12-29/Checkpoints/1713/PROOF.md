# Automatic primitive conormal lines for arbitrary physical q; exact two-unit full-block upper cleanup

2027-01-02 JST. Extends binary automatic primitive source SHA492b328e3cc5d7cdec9dfdd7eb04402ee63f3ebd9a7ed5d32fcb1822e9b003db to arbitrary q>=3 (q2 separately there). Actual pure mark labels and tangent arms only. New true partial upper repair using full q source block, NOT arbitrary q residual source kernel or higher q-fold wedge. Independent math review requested. No numerical tensor ranks.

## 1. Automatic primitive line for any q>=3

Actual local core (q,A,B) with t full ordinary actual pure tangents, u full q-axis radial auxiliary arms, v additional pure scalar q,A,B products. All actual ordinary x labels and extra pure scalar x labels free in C^q, and all actual AB label pairs distinct independently variable original indices. Require
    q<=t,    t+1<=min(A,B),   t(q+A+B-2)+q u+v=qAB-1.             (1)
Then every nonzero vector-valued bilinear conormal alpha(X,Y) in (C^q)^* annihilating these actual columns is primitive (gcd all its nonzero scalar components constant) on a nonempty generic actual label open. In particular any true expected codim1 conormal line primitive. No assumed arbitrary generic normal plane.
Put a=A-t>=1,b=B-t>=1,T=a+b. Actual remaining raw relation:
   R=q u+v=(q-2)t(t-1)+(q-1)tT+q ab-1.
Since t>=q,
   u+v>=ceil(R/q)>=ab+(q-1)T+(q-1)(q-2),         (2)
   R/q>=t+T-1.                                 (3)
For (2), lower bound R/q>=ab+(q-1)T+(q-2)(q-1)-1/q gives the stated ceiling. For (3), R/q>=ab+(q-1)T+(q-2)(t-1)-1/q>=t+T-1 because q>=3 and ab>=1. For every integer k in [0,q-1], s=q-k, one therefore has
    s u+v+t-k>=s(A+B-t-1),                      (4)
since s u+v=(s/q)R+(1-s/q)v>=sR/q and A+B-t-1=t+T-1, t-k>0.

### Full common bilinear factor
If alpha=F(X,Y) lambda with scalar bilinear F nonzero and constant dual lambda nonzero, generic full-spark x list implies lambda annihilates at most q-1 labels among all own ordinary and extra scalar x. Suppose k own and l extra labels annihilated (k+l<=q-1). All t-k surviving ordinary A/B tangent constraints force F to descend to physical quotient dimensions a+k,b+k. Each omitted ordinary label has actual FULL q-axis radial tangent arm, hence imposes independent scalar F(a_i,b_i)=0 regardless lambda(x_i)=0. All u radial and v-l additional pure labels impose same scalar condition. Generic projected pure products span quotient once enough. Need
   u+v+k-l >= (a+k)(b+k).
By l<=q-1-k and (2), left minus RHS is at least
   (q-1)T+(q-1)(q-2)+2k-(q-1)-kT-k^2
   = (q-1-k)T+(q-1)(q-3)+2k-k^2 >=0.
The last quadratic as function k is concave, so min at endpoints; k=q-1 gives zero, k=0 gives (q-1)(T+q-3)>=0. All omission possibilities finite, generic pure projected spanning simultaneous. Thus F=0 contradiction. The omitted own radials are REAL independent original pure AB labels modulo surviving owners, essential for exact count.

### Common nonzero A-linear factor
If alpha=g(X)L(Y), nonzero A-linear g and nonzero linear L:B->(C^q)^*, the actual B-direction tangent arms of k own indices whose g(a_i)!=0 force image L to annihilate their actual x_i. Thus k<=q-1, image contained in s=q-k dimensional fixed actual subspace W from these x_i (full spark). The g factor vanishes on remaining t-k own A labels and on at most A-t+k-1 further labels (any A original A vectors independent). Let k_r radial labels and k_p additional pure labels killed, so k_r+k_p<=A-t+k-1. Each of surviving u-k_r radial labels forces L(b_j)=0. Each of omitted k own labels g(a_i)!=0 also forces L(b_i)=0 by its FULL q-axis radial tangent. These are distinct actual generic B vectors. If number U=u-k_r+k>=B then L=0. Otherwise quotient B by their independent span, dimension B-U. Each remaining t-k own A-direction arm imposes scalar L(b_i)(x_i)=0. Each remaining v-k_p pure label similarly imposes scalar equation. The corresponding x evaluations project to W^* freely generic (W determined ONLY by the k omitted own x labels, which do not appear in this scalar list); AB pairs distinct from omitted/killing radial list. Thus actual scalar equations on Hom(B/kill,W) span its full dual if t-k+v-k_p>=s(B-U). This follows from (4):
   s U+t-k+v-k_p
     >= s u+t-k+v+s k-s(A-t+k-1)
     >= sB.
Generic projected pure spanning of s×(B-U) achieved by independent label basis witness and rank-open. All finite choices of omitted owners and g-killed radial/pure labels checked generically by nonempty open intersection, no need g itself generic. Contradiction L=0. Transpose excludes common B-linear factor by identical counts.

Bihomogeneous components of bidegree(1,1) can only have common nonconstant irreducible factor of degree (1,0),(0,1),(1,1) (min/max multidegrees additive). Full factor includes case all but one component zero. All excluded. This proves statement. For q=2 with 2<=t and t+1<=A,B use the separately proved binary exact result SHA492b... whose degree1 arithmetic handles low t; no need to force (3) for q2.

## 2. Consequence for actual two unit targets sharing ONE full q radial source block

Consider same physical q-width slab of original fourfactor with physical d-row support (or same extra word in repeated actual extra-factor scenario). Local t ordinary,u q-radials,v pure scalar, true local rank oracle (q,A,B), and its actual deletion/insertion/promotion rank at t+1. Require q<=t, t+1<=min(A,B) and actual known local marked gate for t,t+1 (for general q use literal strip gate B>=t+1+2q-1, or stronger known exact theorem). Let two distinct recipient rows have true codim1 residual conormals beta_1,beta_2 after only full q-radial promotions. Their raw is ambient-1, so §1 (or binary primitive source) applies on common label open. They are not proportional as vector-valued bilinear forms: actual ordinary owner in first row appears as one pure d-arm product in second row; its true promotion to full ordinary fills residual codim1 by marked rank, so beta_2 not annihilate its full tangent, whereas beta_1 does. Nonempty actual promote rank-open, all labels genuine distinct.

Since beta_1 primitive, two independent such forms cannot be pointwise proportional: if every 2x2 minor zero, choose a nonzero component, represent pointwise ratio as reduced rational f/g, all g divide all beta_1 components, hence unit; bihomogeneous same degree implies constant, contradiction. Thus at generic freely variable original AB probe pair, beta_1,beta_2 are independent covectors on C^q. Choose ONE full source radial block, actual label owned other C slab in a source d row distinct from both recipients. Label absent both original recipients and not among their already inserted radial blocks. Physical d-vector tilt toward both target rows yields same original q-domain vector evaluated by these two independent covectors, genuine rank2 surjection. No independent copies of source domain. If whole q source projection surjective by actual deletion, this fills both true recipient units (upper), leaving q-2 unused source modes; not claimed injective when q>2.

## 3. General q upper sufficient cleanup using only full donor blocks (q3 exact residue cost especially)

Within ONE actual q slab suppose each local marked row true expected, all actual t,t+1 gate above. Donor local surplus k_i>0, target deficit c_j>0. Total capacities
   a=sum_i floor(k_i/q), b=sum_j floor(c_j/q).
Assume a>=b. First plan b full q-block source labels to fill floor(c_j/q) full blocks at every target row (actual integer bins, all labels distinct per donor). Require enough genuine exterior q-axis radial labels for every chosen full block (e.g. u_i>=floor(k_i/q), or smaller actual used bound). Target after inserting these full blocks has literal coker residue c'_j=c_j mod q, true actual expected marked map. 
For each nonunit residual 2<=c'_j<q use ONE further full source block, whose actual radial insertion fills residual by true expected rank. For unit residuals c'_j=1, pair distinct rows (at most one singleton leftover). Use ONE further full q source block per pair to fill both by §2; for singleton use one full block and ordinary actual insertion. Let F=#unit rows and J=#nonunit positive-residue rows. Sufficient exact integer condition
    a-b >= J+ceil(F/2).
Choose additional labels under remaining donor floor capacities. All labels distinct except intended route of one block to two actual target rows. Source projection onto ALL selected q blocks is surjective by deletion: number used q times never exceeds k_i. Recipient full-block insertions give independent original q-coordinate classes (only up to initial floor quota), and residual pair/singleton target maps onto respective quotient by §2 or actual pure spanning/marked insertion. Joint surjectivity follows by independent source coefficient projections; equivalently pivot on full target blocks, preserve literal promoted conormals, then fill each remaining disjoint recipient group. True physical d-rates on shared selected mark for pair are two scalars, others single. All actual augmented ranks and generic probe conditions on same mark+rate chart. Thus actual full first-order upper transfer whenever these counts hold. Additional partial donor kernels unused, no false deleted-kernel equality after partial one-target use. 

For q=3, J=#residue2, F=#residue1, so J+ceil(F/2)=ceil(R_target/2) where R_target=sum c'_j. In terms of total source and target K,D, R_source=sum(k_i mod3), R_target as above, equivalent exact arithmetic
   K-D >= R_source + 3 ceil(R_target/2)-R_target
(includes a>=b). This allows a substantial upper cleanup even with nontrivial mod3 residues. Lower analog with all full source blocks fitting complete target capacities remains standard; no general injective partial q source proof or q-way unit target evaluation asserted. In particular q>=3 rank1 source after deleting one q block gives conormal plane, which requires separate maximal-minor saturation proof; line primitive alone does NOT settle it.

For several physical q slabs one may use this one-sided upper theorem in each, d-only derivative slab-block diagonal and common rank opens as prior multi-reserved geometry, with other direct columns already full. Physical CP0806 gives original needed rank if actual full support and all respective column conditions verified. No blanket odd-C or AOP claim.
