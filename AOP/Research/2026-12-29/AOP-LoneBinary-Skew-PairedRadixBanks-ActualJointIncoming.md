# Skew high relation bank using paired true pure marks instead of high rectangle labels

Status: standalone actual local rank lemma, for mathematical audit. It removes the h² private-rectangle limitation for one local test (and can witness joint incoming maps). It does NOT solve the global transfer determinant, and no independent scaling of bank columns by owner motions is asserted.

## Setting

Let V=U⊗A⊗B over C, dimensions 2,a,b, N=2ab, S=a+b−1. There are p actual simple radial labels, q=N−p=k S+σ, h=k+1, κ=S−σ>0, 0<σ<S. In a unit-coordinate grouped last-axis specialization, each high node has h true active owners, each low k true owners. Fix m high nodes and one low node, with all owner labels distinct. The claim below is a local rank test, where all other p−m h−k labels are unrestricted actual simple marks. Fix for each high i an abstract desired list of κ relation coordinates and choose any subset J_i of m_i of them, with Σ m_i≤σ. We will witness a true basis for K_i and independence of the selected physical companions in the tested low quotient.

Require k≥1 (h≥2), a,b≥m h+k, and
  C_bank=(a−m h)+(b−m h)+h(h−1)≥κ,
  C_bank−2k≥max_i m_i,
  p≥m(h+2κ)+k.
These are conservative sufficient gates. In particular when m fixed, k small relative dimensions, and σ sufficiently large that κ≤C_bank, the available relation count is O(a+b) even for h=2. The 2κ label budget allows every bank item to be a pair; internal off-diagonal items use one label only. No unused external fictitious marks.

## 1. Exact high direct tangent and bank list

Fix pairwise disjoint coordinate subsets A_i⊂A and B_i⊂B of size h; reserve remaining spaces A_out,B_out. Put all mh actual high marks at
  p_{i,t}=u_{i,t}⊗a_{i,t}⊗b_{i,t}, 1≤t≤h,
where within each high the 2-dimensional binary nonzero lines u_{i,t} are pairwise distinct. Their h genuine affine tangents are a direct sum: outside their own rectangle each row or column arm occurs in only one tangent; on an off-diagonal rectangle cell (s,t), the two tangent arms have distinct binary lines; each diagonal owner's binary tangent is the whole binary plane in that cell. Thus dim T_i=h(S+1).

For every coordinate row a_x in A_out use the two true simple radial labels
  x_+=(u_{i,1}+u_{i,2})⊗a_x⊗(b_{i,1}+b_{i,2}),
  x_-=(u_{i,1}-u_{i,2})⊗a_x⊗(b_{i,1}-b_{i,2}).
Their independent two-dimensional span intersects T_i in exactly the line
  v_i=(x_++x_-)/2
     =u_{i,1}⊗a_x⊗b_{i,1}+u_{i,2}⊗a_x⊗b_{i,2}.
Indeed the cross binary/B coordinates of x_+−x_- are outside T_i because each of the two binary pairs is independent. The companion y_i=u_{i,1}⊗a_x⊗b_{i,1} is independent from the pair span. The corresponding unique true owner-component relation has component y_i in owner1 and v_i−y_i in owner2, with the radial v_i belonging to the span of the two chosen actual labels. Physically varying only owner1's last coordinate toward the tested low produces the class of y_i (up to the common sign convention) in its quotient.

For every coordinate column b_y in B_out, symmetrically take
  x_±=(u_{i,1}±u_{i,2})⊗(a_{i,1}±a_{i,2})⊗b_y.
The same statements hold with companion u_{i,1}⊗a_{i,1}⊗b_y.

For each internal off-diagonal cell a_{i,s}⊗b_{i,t}, s≠t, one true simple mark
  x=(u_{i,s}+u_{i,t})⊗a_{i,s}⊗b_{i,t}
belongs to T_i; choose companion y=u_{i,s}⊗a_{i,s}⊗b_{i,t}. Its unique true components are in distinct owners. Use physical owner scalar coefficients λ_{i,t} all distinct (e.g. λ_{i,t}=t). For internal mark its transferred class modulo the common radial span is (λ_{i,s}−λ_{i,t}) y; for each paired outside bank, transferred class is (λ_{i,1}−λ_{i,2}) y. All nonzero constant factors, because v_i itself is radial. Thus chosen companions are genuine simultaneous transfer columns, although their individual weights are not freely independent.

The row/column bank items and internal cells occupy pairwise disjoint tensor coordinate subblocks, for one high and across distinct highs: outside A times B_i, A_i times outside B, and A_i times B_i. Every bank item of high j≠i has its span disjoint from T_i (its A and B support avoid A_i,B_i). Each bank item is disjoint from all high owner radial lines. Choose any κ bank items for every high. B_i^bank denotes their simple-label span; its dimension b_i is κ plus the number of paired items, ≤2κ, and dim(B_i^bank∩T_i)=κ exactly. The companion choice adds one independent vector per chosen item, within its own coordinate subblock.

## 2. Actual true relation bases in a common tuple

Fix all high owners and all chosen bank simple marks as above. For any one high i, let F be the span of these fixed simple labels, including all high owners. Then
  dim F=mh+Σ b_j,
  dim(F∩T_i)=h+κ.
The latter follows from the coordinate supports and the h own diagonal radials. Hence
  dim(T_i+F)=h(S+1)+dim F−h−κ
             =hS+dim F−κ,
and N−dim(T_i+F)=p−dim F because q=hS−κ. All remaining p−dim F actual simple marks are unrestricted; since the true Segre simple products span V, they can be chosen successively outside the current proper subspace, to extend T_i+F to V. This is a nonempty open on the unrestricted product of remaining labels. The same for every i; finite intersection of these opens gives all exact complement ranks simultaneously, with all simple labels independent. In particular on that common open
  T_i∩P = (own high radial lines) ⊕ span(bank relation v_i),
where P denotes span all p actual labels: dimension fixed h+κ, with contained direct independent listed vectors. Thus the high genuine relation space after mod own radial column identifications has dimension κ, with precisely these bank coefficients as independent basis. This is actual relation geometry, not a free quotient assumption.

## 3. Low projection witness simultaneously with retained companions

Choose k reserved coordinate rows in A_out and k reserved columns in B_out (possible by a,b≥mh+k). Assign the m_i selected label coordinates of high i to distinct bank items NOT using any of these reserved rows/columns (internal offdiag items always allowed). This is possible by C_bank−2k≥m_i. Choose the other κ−m_i bank items arbitrarily from remaining bank items; they may occupy reserve rows or columns, but their companions are NOT retained. So the special bank list can witness any prescribed selected coordinate positions.

For the tested low put its k actual marks at paired distinct reserved rows and columns:
  w_l=v_l⊗a'_l⊗b'_l, 1≤l≤k,
where v_l are pairwise distinct binary lines and none is any of the finitely many lines u_{i,1}±u_{i,2}. For this low let E be the span of all high owners, all their bank simple labels, and all their selected companions. It has dimension dim F+Σ m_i. All E tensors vanish after projection onto U⊗A_out⊗B_out. The true low projected tangent sum (actual low base points in that outside product) is direct, using distinct A,B coordinates and distinct binary lines; outside dims each ≥k. Therefore any vector of T_low whose outside-product projection vanishes is a sum solely of the low true A and B arm variations into ⊕A_i and ⊕B_i:
  Σ_l v_l⊗a'_l⊗β_l + v_l⊗α_l⊗b'_l,
with β_l∈⊕B_i and α_l∈⊕A_i. This follows by splitting the actual tangent source into outside variables and inside A/B variables; the projected kernel within each outside actual tangent is zero as an ambient tangent vector, and the projected tangent sum direct.

Consider the reserved row a'_l and high B_i coordinates. By construction E restricted here is either zero or the two-dimensional bank pair span
  span((u_{i,1}+u_{i,2})⊗(b_{i,1}+b_{i,2}),
       (u_{i,1}−u_{i,2})⊗(b_{i,1}−b_{i,2})).
The two binary vectors and two B vectors are each independent, so the only nonzero simple tensors in this plane are the two original rank-one lines: any combination with both coefficients nonzero has matrix rank2. Since v_l lies in neither binary line, a tensor v_l⊗β_{l,i} in this plane must vanish. The distinct reserved rows separate every l, and different B_i coordinates separate i. Thus β_l=0 for all l. Symmetric reserved columns give α_l=0. Hence T_low∩E=0.

The fixed T_low has dimension k(S+1), and its k own radial labels lie in T_low, independent from E. Remaining free simple labels after these k and high fixed F count p−dim F−k≥0. We can choose them successively independent modulo T_low+E, because
  dim(T_low+E)+(p−dim F−k)=kS+p+Σ m_i ≤N
by Σ m_i≤σ. This witnesses the low quotient rank of all selected actual transferable companion columns: in V/(T_low+P), those columns independent, with actual quotient dimension σ. No extra labels. In particular it witnesses one nonempty open of the same product where only high owner/bank labels fixed and all other actual labels free; the low special coordinate placement was just one point of that product. Intersect this open with each high complement open from Section 2. The true high basis description holds there, and all selected physical columns are independent simultaneously in the tested low quotient.

For m_i chosen as desired and Σ m_i≤σ, this is a genuine local block-column rank witness. It is not a proof that arbitrary column subsets for different lows are simultaneously independent in one FIXED bank basis (bank placement can differ); it proves intrinsic rank statements when the entire column space or a specified actual rank test is invariant under changing that basis. In particular, complete high-to-low joint rank min(σ,mκ) follows by choosing Σ m_i=min(σ,mκ) with all per-high selected counts≤C_bank−2k. If C_bank−2k≥min(κ,σ) then this condition automatic. On an unrestricted actual tuple, the intrinsic joint rank statement is open, so finite intersection over any fixed bounded collection of tested high subsets/one-low targets is valid. External independent maximized maps may still be correlated; the global transfer rank needs its own proof.

## Limits

Physical scalar motions for every high-to-low edge are genuine but not independently scalable bank columns. In particular for h=2 there is only one relative owner velocity on each edge. This source does not justify a terminal full exterior-span assertion or arbitrary forest pivot assembly; those require further witnesses. The lemma replaces a previous h² private-rectangle limitation in local incoming tests, especially k≪min and κ moderate. It does not cover narrow submacro formats when m h occupies most of the smaller factor, nor prove all large skew lone binary.