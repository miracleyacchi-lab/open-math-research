# Actual arbitrary-s bridge group and helper-mask Gale packet in matrix cores

2027-01-01 JST. New mathematical proof candidate extending MATRIX-HIGHQ-HELPER-PACKETS.md SHA e73628ba20bb6962555e14e2582f229932b70a72b79d52c637a5b41211d79c12. Here s=floor(H/q)>=3, true group quotient r=H mod q. New symbolic rank witness on actual bridge diagram using actual q2 inner square, strip chains, literal pure remaining labels. No generic unrelated quotient assumption; no Lean or whole AOP; independent audit required. No raw matrix runs.

## 1. Exact scope and guard

Matrix core A×B, P=AB,G=A+B−2, integer q>=3 with q<=G−2, H=G+q=s q+r, s>=3, 0<r<q, n=P−H (genuine total core radials). Retain earlier actual StrongQFrame at full n from SYMBOLIC-Q-SKEW-ADDENDUM SHA080bd9c26bdf7f2726f1691001270ae11bc8177f995b675b02893f60f8787cf6. For nondivisible q plane Gale need actual group residual quotient of dim r.
Write
  g0=gcd(q,r), k*=q/g0, l*=r/g0, k=floor(q/r), u=q−k r, h*=u/g0 (u can 0).
Sufficient actual geometry guards in an orientation:
    A>=s, B>=s+r,
    floor((A−s)/s) floor((B−s)/(s+r)) >= k*−1,
    A−l*−s>=0, B−l*−h*(s+r)>=0,
    floor((A−l*−s)/s) floor((B−l*−h*(s+r))/(s+r)) >= k l*,
    n >= [s+(s−1)r] k* + l* + l* h* r.
These explicitly guarantee actual coordinate tile witness counts, not arbitrary generic linear spaces. May swap A,B. We prove exact marked rank min(ABC,Cn+tG), any t ordinary+w genuine C-axis aux, t+w=n, other aux0, every C≥1. Divisible r=0 earlier strong-frame exact Gale, no extra capacities needed. If these nondivisible guards fail, no assertion by this source.
Important s-group selected labels distinct; each group needs (s−1)r additional distinct RADIAL bridge labels, chosen from otherwise unused labels of full n core tuple. They need not be separate new tensor directions. Helper labels likewise in existing n-radial list. 

## 2. Symbolic s-group exact actual quotient on bridge-only diagram

Choose one selected owner group of size s with first factors x_i independent, second base y_1,...,y_s independent. For i=1..s labels p_i=x_i⊗y_i. Choose r additional genuine second vectors z_h, with y_i,z_h independent (B>=s+r). For each h=1..r and i=1..s−1 place distinct spare owner radial 
    b_(i,h)=(x_i−x_s)⊗z_h.
These are literal pure products. For ALL i the projected direction x_i⊗z_h in W=M/S equals D_h=x_s⊗z_h, so D_h belongs to EVERY group's actual projected core tangent. Need show this exactly spans their common r-dimensional intersection, each actual normal q-plane, sum of s normals direct, at a nonempty open on bridge-only diagram with any other designated groups' bridges also imposed. We construct rank witness for each selected group, with other group bridge constraints retained.

Use independently chosen actual bases so this selected group's x_i=e_i,y_i=f_i coordinates i=1..s, z_h distinct outside column basis (h=1..r). A relation Σ_i F_i=0 among these actual s conormal spaces is a matrix cell coefficient vector v_ab∈C^s with sum zero. Because F_i kills its actual own tangent at e_i⊗f_i, component i zero in every cell of its row or col. All selected diagonal cells zero from radial constraints. More generally every radial mark imposes corresponding linear equations for each of the s F_i coefficient functions simultaneously.
 
### Inner square and outside submatrix, including all other designated groups

Inside selected s×s square, choose total s(s−2) pure marks INCLUDING the s selected diagonals with true q2 normal s-plane direct span on actual matrix (s,s). For s>=4 this is a direct use of accepted PROOF.md SHA38444a374bc01b5896ea02de24cc58654cdd7e39f54b8aa9a1f839ce0767caae: H_inner=2s, q=2, strong s-plane sum full, and generic selected s label first and second factors each independent. Independent GL's of the inner physical factor spaces send those s actual labels precisely to coordinate diagonals, preserve true conormal rank; remaining s(s−3) inner radials genuine pure. For s=3 there are only 3 inner radials (selected diag); each owner normal restricts to independent two offdiagonal coords in complementary 2×2, their 3 planes disjoint; simple direct proof. Thus restricting F_i to selected square yields genuine inner owner normal restrictions with relation sum0 ⇒ all inner cell v zero. We don't assume arbitrary subspace inside group square.

Outside submatrix (row a>s,col b>s), choose pure basis to kill ALL its cell coefficients. If there are other specified groups in this local packet, place THEIR entire selected cores and (s−1)r bridge radials in distinct coordinate s×(s+r) tiles of outside submatrix. Capacity first inequality. In each tile choose base owners opposite matching diagonal e_i⊗f_i and bridges(e_i−e_s)⊗z_h; their w0=s+(s−1)r literal radial marks independent (disjoint base columns; s−1 independent row differences in each bridge column). Distinct tiles disjoint slots ⇒ all other specified group radial marks independent within outside submatrix. Extend this list to a pure basis by freely choosing remaining otherwise-unused actual radial labels (pure products span outside matrix). Thus every outside cell v forced zero, without breaking ANY other designated group's actual bridge formula. All extras/helpers not in prescribed group/bridge labels are free at this bridge-only stage; they can fill any needed radial positions. We are not assuming their eventual helper formula now.

### Bridge strips and remaining row/col strip chains

For each chosen z_h outside column bridge, true bridge radials impose v_(i,h)=v_(s,h) for every i<s (indices refer to selected-row entries in that column). Since individual v_(i,h) has component i zero, common coefficient vector has all s components zero. Thus every cell of this selected-row bridge strip vanishes in relation.
Remaining strips: every outside column not a bridge, with its s selected row cells; and every outside row, with its s selected col cells. Number
   m=A+B−2s−r=(s−1)(q−2)
since H=sq+r, G=H−q=A+B−2. 
For each remaining strip choose ONE leftover selected index i0. Among other s−1 selected indices place s−2 genuine pure chain marks connecting consecutive indices: for col strip b use (e_i−e_j)⊗f_b along path, row strip use e_a⊗(f_i−f_j). Their actual radial relations force all these s−1 cell vectors equal. Each has own component zero, so the common vector has s−1 components zero and sum0 -> zero. Leftover cell v at selected index i0 lies in L_i0={sum0, ith0}, dimension s−2. No assertion that different L_i disjoint for s>3.
Partition m strips into q−2 clusters of s−1 strips each, choose leftover indices distinct within each cluster (e.g.1,...,s−1). In each cluster connect its leftover cells by a path of s−2 genuine pure marks:
- two outside columns b,b' with different leftover selected row i,j: choose (e_i+e_j)⊗(f_b+f_b'); cross cells previously killed by own strip chains.
- two outside rows analogous.
- one outside col b left i and one outside row a left j: (e_i+e_a)⊗(f_b+f_j); crossed selected-square and outside×outside zero.
Each imposes sum of two leftover vectors zero, hence all cluster values equal up to sign on connected path. Distinct s−1 leftover index zero constraints and sum0 force this common vector zero. Thus relation vanished on ALL cells. This is actual pure-cell computation, not generic relation matrix rank number.
Exact radial independence:
- inner pure list independent, outside basis independent, direct disjoint slots.
- chosen bridge radial rows s−1 independent differences per strip, disjoint from other strips.
- each nonbridge strip's s−2 chain labels independent along path on its s−1 coordinate positions, zero at its leftover cell.
- final cluster path marks have leftover coordinates only at their two endpoints, all earlier labels zero on these coordinates; crossed cells are nonleftover/inner/outside. Their path incidence columns (two nonzero endpoint entries each) independent, clusters disjoint. Thus any radial relation first kills all final cluster marks, then strip chains, then bridges, inner/outside radials. 
Exact total radial count
    s(s−2)+(A−s)(B−s)+r(s−1)+m(s−2)+(q−2)(s−2)
      = AB−s q−r = n.
All remaining freely varying labels available to complete this roster, since counts exact and other actual group radials already included in outside basis. No duplicate bridge labels. 
Moreover r common directions D_h truly independent modulo S: each lives in its own bridge strip's s-dimensional selected-row coordinates, where ONLY s−1 difference radials span the hyperplane of differences; all other radials' supports in other strips/inner/outside (crosses from chain marks never touch bridge strip's selected rows). Thus their classes survive independently; each in common projected U_i by the actual bridges. On this same witness group normal relation zero ⇒ s true N_i sum direct. Each dim≥q by generic dimension count (own radial in tangent∩S), Q dim H. Since common primal intersection contains r independent D_h, normal sum dim≤H−r=sq; directness and each≥q imply exactly q each and sum dimension sq. Therefore D_h are ACTUAL BASIS of common primal intersection, group dual quotient dimr, not hypothetical. 

This is a nonempty exact minor/open in the bridge-only parameter diagram with ALL other groups' bridge formulas retained (other groups placed in outside tiles as shown). For every designated group g repeat this existence argument with its own selected labels used as diagonal/bridges; no demand coordinate specializations simultaneously. Same irreducible bridge-only pure diagram: each group has independently variable first/second factors and z_h, extra and remaining labels freely varying; bridge labels literal formulas. All true group quotient rank opens meet, selected normal dimensions q, actual r directions basis. This is the needed group diagram, stronger than subset ranks alone. 

## 3. Actual helper-mask packet for arbitrary s

Select Kp<=k* disjoint s-owner groups and L<=l* extras. Need actual residual rank min(q L,r Kp). All designated bridge labels, helpers distinct from these targets and extras. Use EXACT same private/shared assignment as high-q helper packet, now pair groups replaced by s groups:
- If columnfull qL≤r Kp, give each extra k private groups, choose h=ceil(u L/r) shared groups, assign u distinct shared directions to each extra (disjoint).
- If rowfull r Kp≤qL and Kp≤kL, give groups privately across extras each ≤k. If rowfull Kp>kL, give k private each and h=Kp−kL shared groups; assign all r h dirs disjointly across extras each at most u.
Thus h≤u/g0=h* (integer ceil bound since L<=r/g0), private groups ≤k l*, and tests per extra ≤q. 
For every UNASSIGNED shared direction D_(j,h)=x_(j,s)⊗z_(j,h) for extra e with actual pure p_e=u_e⊗v_e, choose one distinct spare actual radial helper 
   R_(e,j,h)=(x_(j,s)+u_e)⊗z_(j,h).
Its difference from shared dir is actual tangent arm u_e⊗z_(j,h), so EVERY extra normal in N_e kills that unwanted direction exactly. No constraints on assigned dirs. Counts: Kp [s+(s−1)r] group origin+bridge labels +L extra + L h r helpers ≤n. All labels distinct. Helpers may initially cause true group quotient dimension >r; they are only rank evaluation witnesses, not proof of actual quotient there. 

### Actual single-extra evaluation rank on common helper diagram

Fix one extra e, specialize extras to distinct actual reserved rows u_f and cols v_f. Quotient by actual T_e deletes its own row and col. Reserve other L−1 extra rows/cols, plus s COMMON rows for all shared groups. Give each shared group distinct literal (s+r) columns: base y_1..y_s and bridge z_1..z_r, all disjoint across shared groups and extra cols. Shared groups use same s coordinate row directions in this witness, permitted special. Its s diagonal radials + (s−1)r bridge radial difference vectors independent; with all r D_h complete all s row coefficients in each bridge col, while diagonal base cols occupied independently. Thus their union independent even if some D untested. Place every private group in disjoint literal s×(s+r) coordinate tiles in remaining area, capacity by guard: rows A−L−s≥A−l*−s, cols B−L−h(s+r)≥B−l*−h*(s+r), tiles ≥k l*. Each tile same group radials+directions independent; all disjoint. 
In actual quotient by T_e, every e-targeted helper projects to exactly its unwanted D, independent of group radials and of tested assigned directions. Helpers targeted at different extra f≠e have unique coordinate component u_f⊗z_(j,h) on reserved row u_f and shared column z. Because one helper per f and direction and shared bridge cols distinct across all groups, unique such coordinate, disjoint from all other helpers/tiles/#extra p_f reserved cols. Thus all special projected radial rows (except own extra whose tangent removed) + private and assigned tests independent; eliminate other helper coefficients first by their unique reserved coordinates. Add remaining freely chosen pure radial labels generically to extend actual quotient independence: P−G−1=n−1+q, and tested count≤q; thus possible. Hence actual extra normal q dimension exactly and test evaluations full rank. 
This witness for every specified extra e respects SAME restricted helper formulas and all other group labels/bridge formulas; only coordinate placements differ. Nonempty actual rank-opens per extra meet on irreducible helper diagram. Structural zeros hold identically. With literal incidence coefficients1 for each extra on its private+shared groups,0 others, unassigned shared coords killed by each nonassignee, private outputs depend solely on own extra, therefore actual evaluated compound rank min(qL,r Kp) by tested full rows/source assignment. All true extra normal dimensions q with basis charts, not a dimension bound.
 
### Release to exact quotient rank

Release HELPER formulas only, keep all bridge labels literal. Selected extra normal dimension q and nonzero test compound minor on chosen D_h are open on this common bridge-only diagram; proved nonempty by helper witness. Intersect with actual exact group quotient basis/dimension open proven in §2, where helpers are freely generic. Then same D_h truly basis entire group quotient dual, so the nonzero minor is actual quotient rank. Lift THIS nonzero true quotient rank to full unrestricted generic n-core via rank-open pivot chart, as actual group normal sum dim sq is exact at that tuple. This is the critical step; don't release literal bridge before verifying exact quotient basis. Thus local packet property on actual generic labelled tuple; all finite arrangements by label permutation intersect.

## 4. Exact global packet Gale and limitations

t ordinary+w actual C-axis aux, t+w=n. True radial C⊗S dimension Cn, projected ordinary each width G. As standard, if C>=t true last independent. Else K=t−C genuine Gale basis dimension K, normal equations g_i⊗N_i q t rows on KH unknowns. If t≤Ks or t≥K(s+1), direct coordinate group sums from actual StrongQFrame give min(qt,KH). Middle t=Ks+b leaves r-dimensional quotient per actual group size s, b extras, need residual min(qb,rK). Use gcd-minimal perfect packets k*=q/g0 groups,l*=r/g0 extras, plus one partial packet with ceil(q b0/r) groups or ceil(r k0/q) extras, exactly as GCD-AND-TWOAXIS-Q-PACKET.md actual finite budget but here local rank via genuine bridge-helper witness. All core packet properties on same generic labelled tuple; disjoint packets use their own extra owner incidence sum of assigned actual coordinate rows. Baseline g full rank, true last label kernel realized by quotient and perturbed to nonzero labels while rank-open. Thus actual Gale eq rank min(qt,KH), projected J=min(tG,CH), add Cn exact marked min(ABC,Cn+tG). 
For every literal conditional guard accepted, true critical rank at n supplied. If neighboring actual count n±1 also supplied by appropriate separate theorem, monotone all-rank interval as before; no assertion that every count in middle balanced gap passes these capacities. This result treats arbitrary s but strong tile+helper count guards are conservative, especially large r/g; no claim of universal nondivisible elimination. No PAPER ceiling, no raw rank sweep.
Independent audit requested especially inner s×s actual q2 anchor, strip-chain radial count independence, other-group outside tile completion on common bridge diagram, and helper-only release.

