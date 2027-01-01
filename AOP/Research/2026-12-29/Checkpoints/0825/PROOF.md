# Physical small-room mixed binary transfer by variable receiver osculating probes

2027-01-01 JST. Actual characteristic-zero one-sided first-axis transfer, using the independently audited CP0813 local exact binary mixed rank and CP0806 common-core Schur formula. The new geometric ingredient is a genuinely realizable receiver coker whose one-owner scalar probe family contains an osculating family. It gives joint coverage of multiple underfull binary receivers from one donor of adjacent population, not only separate pairwise nonzero maps. No assumption of full local Hom, no independent arbitrary row matrices, no claim that all mixed signs are solved.

## 1. Precise global finite gate, including any axis permutation

Split any chosen Segre vector dimension a into actual pair planes C_i (dimension 2 each). Write the other two vector dimensions B<=C, ell=B+C-2, M=BC, and fix an integer R of labeled actual marks. The suite below also permits ONE unmoved odd-axis singleton with full local span by the separately proved singleton matrix law, or other independently justified full local blocks; those are not part of this transfer gate. Start with u pair planes, each receiving either t or t+1 own marks. Let d_D>=1 donors use t+1, d_Q>=1 receivers use t. (Their counts plus any separately allowed extra block populations sum exactly R.) Put H=M-R and
    delta=2H-t*ell.
Require
  (i) 2<=t, t+1<=B<=C, R<=M, R-1<=(B-1)(C-1);
  (ii) 0<delta<ell, t-delta>=2 even;
  (iii) either t is even, or (B-t)+(C-t) is odd;
  (iv) each receiver is assigned to exactly ONE donor, and a donor assigned j receivers satisfies j*delta <= h0=(t-delta)/2.
In particular (iv) is possible whenever d_Q <= d_D floor(h0/delta). These gates admit t-delta even with t odd and odd core remainder; even t allows any core parity. They are sufficient, not asserted necessary. No t=1 use, no donor population above B.

Then the actual sum of R full affine tangent spaces spans the entire ambient a*B*C. This is a *global upper* theorem (in particular at true critical ceiling if the stated gates hold); no independent claim of lower rank except by separate true lower theorem or perfect equality. If an extra odd singleton is present its local projected actual tangent/foreign-first-arm span must independently be full at its assigned population, e.g. by BC-max(0,(B-k)_+(C-k)_+-(R-k))=BC. Its extra core labels are simply external to every pair. We leave it unmoved. Any split axis is allowed; no requirement that it be the smallest.

## 2. Exact inherited common-core maps

All R actual labeled nonzero core pure vectors p_l=y_l⊗z_l in W=C^B⊗C^C lie in the common S=span p_l. For generic actual core factors, dim S=R, and every U_l=(T_{p_l}+S)/S inside bar W=W/S has dimension ell. Indeed the quotient by T_{p_l} of the other R-1 generic pure core vectors has independent projections when R-1<=(B-1)(C-1), using the tensor-product quotient (B/y_l)⊗(C/z_l) and coordinate pure basis witness. Intersect every such nonempty open and the generic S rank open. This establishes the actual CP0806 hypotheses; they are not assumed for arbitrary specialized coordinates.

For a width-two group I, owning z marks with nonzero first vectors x_l in its real 2-plane, the quotient source map is
    J_I: direct_sum_{l in I} U_l -> C^2⊗bar W,
    (v_l) -> sum_l x_l⊗v_l.
The original common first-axis-arm fiber contributes a*dim S. CP0813 exact actual mixed binary rank says the group's ordinary projected span with z own + R-z external pure labels has rank min(2BC,2R+z*ell), at common generic actual core factors and true own x. Thus J_I has rank min(2H,z*ell). This holds for z=t and t+1 by (i). Receivers are injective with coker dimension delta. Donors surjective with ker dimension kappa=ell-delta.

For each donor D choose ONE actual owner l_D (fixed thereafter). Delete that owner from its quotient domain (it becomes an ordinary external pure label in S, which stays unchanged). The t-owner map J_D^- is likewise generically injective with coker delta by CP0813. For K_D=ker J_D, the component projection
    pi_l: K_D -> U_l
is injective: zero component would be kernel of J_D^-. Its image has exact dimension kappa=ell-delta, hence codim delta in U_l. Dually pi_l^*:U_l^* -> K_D^* is surjective with kernel dimension delta. These dimension equalities are independent of receiver slopes. Both the donor max rank and deletion max rank are nonempty rank-open conditions on the SAME full physical owner/core parameter space (own t and own t+1 may use different witnesses but in the same unconstrained input space). When selecting generic core factors first, their intersection has a nonempty slope fiber over a nonempty core open: expand each witnessing polynomial minor in slope variables and require a nonzero coefficient. Choose donor slopes in these fibers and FREEZE them before receiver slope choices below.

The CP0806 exact one-sided physical transfer says that changing donor owner mark x_l into x_l+sum_j u_lj with u_lj in recipient plane C_j leaves S unchanged, original owner component nonzero, and gives exact gain rank Phi on quotient, where Phi on donor kernels into receiver cokernels has pair block
    z in K_D -> pi_Qj sum_{l in D} u_lj⊗z_l.
No independent entries inside a block presumed. The coefficients for separate donor/receiver pairs are physically independent (distinct addends in direct-sum planes, distinct source owners across donors). We will use exactly one selected owner l_D and one fixed recipient coordinate of u_lj for each assigned pair.

## 3. Receiver witness leaving one distinguished strip coordinate

Fix a specific receiver owning t labels, and a specific EXTERNAL label l (the chosen donor owner) among the R-t other labels. We prove a nonempty generic-core open on which a finite family of receiver slope choices supplies enough probe subspaces at this SAME l for arbitrary quotient avoidance.

Use the exact actual binary conormal from CP0813: receiver own core products y_i⊗z_i=e_i⊗e_i, i=1,...,t, own first vectors (1,mu_i) with distinct slopes. Put p=B-t,q=C-t. Own conormal pair-valued bilinear form has zero head×head; at head i×Ccore equals w_i phi_i, at Bcore×head i equals w_i psi_i, w_i=(-mu_i,1); core×core arbitrary two component F. Thus own conormal dimension Cdim=2BC-t(B+C). Since delta>0, p+q>0. By transposing B,C when needed choose a distinguished Ccore basis coordinate v_* (if Ccore empty then use Bcore and transpose the following argument). We leave all t variables phi_i(v_*) free initially.

We explicitly remove all other variables by genuine pure external marks adding 2 independent conditions apiece. First all core×core cells individually kill their two F components. For each non-distinguished Ccore coordinate v, pair the t head indices by matching and mark (y=e_i+e_j,z=v); imposes two independent phi values since w_i,w_j independent. Likewise for each Bcore coordinate k, mark (y=k,z=e_i+e_j) to pair psi. If t even, these fill all other strips. If t odd, use matching all except ONE head per each non-distinguished core coordinate, then pair consecutive omitted variables across two coordinates on the same side, assigning differing omitted head indices 1 and 2. The actual pair of sums y=e_1+e_2,z=v+v' (or transpose) kills two remaining variables because crossed terms already killed. By gate (iii), in odd t case the total number of nondistinguished core coordinates p+q-1 is even; the two sides' counts p and q-1 have same parity. If both odd, final omitted phi and psi variables choose different heads 1 and 2 and use actual y=e_1+k,z=e_2+v (v not distinguished); core×core and head×head already zero, two independent w's. Thus all other strip variables killed without touching any phi_i(v_*). This is precisely CP0813 matching mechanism on all *other* core coordinates, preserving dependence on the actual distinct mu_i throughout. Each physical mark is a nonzero pure product. Total number used (Cdim-t)/2, integer by parity gate.

Now h0=(t-delta)/2>=1. Add h0 actual external marks
    z=v_*,
    y=g_j=sum_{i=1}^t tau_i^j e_i,   j=0,...,h0-1,
with fixed pairwise distinct scalar tau_i, e.g. 1,...,t. Designate the actual label l as the j=0 mark. All other external labels can be assigned bijectively to the preceding matching/core roles and these h0 labels: total count
    (Cdim-t)/2+h0=(Cdim-delta)/2=R-t.
No extra physical label and no different labels per slope choice. These core products are frozen while receiver slopes vary. Let G_{ji}=tau_i^j, j=0,...,h0-1. Remaining receiver conormal is
    H_phi(u,v)=sum_i (-mu_i,1) phi_i e_i^*(u) v_*^*(v),
    G phi=0, G diag(mu) phi=0.
The two equations at every g_j are the actual first-arm annihilation. This row space lives on genuine residual variables from the matching construction, not abstract E entries. At label l=g_0⊗v_*, choose only the SECOND coordinate of the recipient first-factor displacement. Its first-jet probe on core tangent is phi functional on y-variations; since G row0 sums phi_i=0, it vanishes on y_l radial, and these phi row functionals embed injectively into the raw ell-dimensional core tangent dual at l (omit a nonzero y_l coordinate and one z_l coordinate for gauge). Every component of H_phi annihilates all pure labels, hence it descends through the actual S quotient. At this special core witness, U_l itself need not have generic dimension; we use the raw tangent gauge for rank-open lifting, then the generic core hypotheses of §2.

## 4. Exact Vandermonde kernel and osculating receiver slopes

Let d0=h0+delta-1, so t=2h0+delta. Define weights omega_i=1/prod_{j≠i}(tau_i-tau_j). Lagrange interpolation shows sum_i omega_i tau_i^m=0 for 0<=m<=t-2 (coefficient of degree t-1). Therefore
    K_pol=ker G={ (omega_i A(tau_i))_i : deg A<=d0 }.
Inclusion follows by degree bound d0+(h0-1)=t-2; equality by Vandermonde dimension t-h0=h0+delta=d0+1.

For scalar xi away from tau_i, let P_xi(T)=(T-xi)^h0 and choose physical receiver slopes
    mu_i=1/P_xi(tau_i).
For generic xi these are distinct (each pair equality excludes roots of a nonzero polynomial); choose all finite sample xi as distinct real integers larger than all positive tau_i, then distinctness and nonzero denominator immediate. In the displayed conormal, write phi_i=omega_i A(tau_i), G diag(mu) phi=0 iff A(tau_i)/P_xi(tau_i)=B0(tau_i) for a polynomial B0 of degree<=d0. Thus A-P_xi B0 polynomial degree<=h0+d0=t-1, with t distinct roots, so identically zero. Hence precisely
    A=P_xi T0,  deg T0<=delta-1,   B0=T0.
Actual receiver conormal dimension delta for EVERY such allowed xi, with full expected local column rank. Its true owner-coordinate probe subspace on the raw core tangent at l is identified by the injective map of §3 with P_xi Poly_(delta-1) subset of K_pol's polynomial coefficient space. All rows are obtained with the SAME physical coordinate u_l=(0,1); no independent coefficient per row.

## 5. Arbitrary quotient avoidance by Wronskian, finite set jointly generic

View Poly_d0 as vector space dimension h0+delta. For ANY linear subspace Z of the full raw core tangent dual with dim Z<=h0, projection of the embedded K_pol into quotient by Z has rank >=delta. Let L be this projection map restricted to polynomial space. The curve (T-xi)^d0 linearly spans Poly_d0 as xi varies (binomial coefficients nonzero in char0, Vandermonde). Thus its projection L((T-xi)^d0) spans a space of dimension>=delta. Choose delta linear coordinate functionals on the projection space giving delta linearly independent scalar polynomials f_i(xi); indeed a relation among those polynomial functions would annihilate the curve's linear span. Their Wronskian determinant of derivative orders 0,...,delta-1 is not identically zero over characteristic zero: take invertible linear combinations to arrange distinct leading degrees, then leading coefficient of Wronskian is product of nonzero leading coefficients times the Vandermonde of these leading degrees (falling factorial polynomial degrees 0,...,delta-1). Their sum leading degrees >=delta(delta-1)/2 and the Vandermonde is nonzero. Wronskian degree <=delta*d0. The span of derivatives of (T-xi)^d0 in these orders is EXACTLY P_xi Poly_(delta-1), since they are nonzero scalar multiples of powers (T-xi)^(d0-j) for 0<=j<=delta-1. Hence some xi gives delta independent projected probe rows, i.e. intersection of probe subspace with Z zero.

More strongly, choose one fixed finite list Xi of delta*d0+1 distinct allowed xi as in §4. For EACH Z, some corresponding Wronskian (depending on Z) nonzero polynomial of degree<=delta*d0 implies one xi in this same list works. Thus at the special physical core witness,
    for EVERY h0-plane Z in the raw tangent dual (and hence every smaller plane),
    some one of these finitely many actual slope choices gives a probe δ-plane disjoint from Z.
This is simultaneous arbitrary-quotient avoidance with a finite family, not a genericity claim per uncountably many independently chosen slope witnesses.

Lift this property to a SINGLE nonempty Zariski open of actual unrestricted core factors, retaining the SAME finite absolute slope tuples associated to Xi:
For each slope tuple, the receiver mixed annihilator has exact dimension delta at the special core witness, hence on a rank-open chart. Choose its basis rationally there by solving pivot equations; its contraction at the raw core tangent gauge at l gives a δ-dimensional row space at witness, so restrict to the corresponding nonempty rank-open chart simultaneously for all finite tuples. The gauge is regular on a neighborhood chart of nonzero chosen coordinates of y_l,z_l. Thus for each xi we have a regular Grassmannian-valued δ-plane B_xi(core) inside the fixed ell-dimensional raw tangent dual (choose pivot minors to trivialize). The *bad incidence* with Z in Gr(h0,ell) is the closed condition
    B_xi(core) ∩ Z nonzero for EVERY xi in the finite list.
Each condition is determinantal (rank of concatenated basis vectors <h0+delta) and intrinsic on Grassmannian, independent of basis charts. Projection of this closed incidence onto the common regular core chart is closed: the Grassmannian of Z is projective (standard closedness of projection with projective fiber). At the exhibited physical core point the fiber is empty by Wronskian. Therefore complement is a genuine nonempty Zariski OPEN in actual core space. This avoids using only Euclidean neighborhoods or separately chosen open configurations per quotient. Over the generic core open from §2, the raw tangent gauge projects isomorphically onto U_l, so we obtain the identical arbitrary-h0-quotient avoidance property in U_l^*. This is proven for any given receiver group and any designated external l by relabeling the physical marks; no constraints on other groups' x factors.

## 6. Common generic core, donor projection, multi-receiver exact actual map

Use the above nonempty core opens for every assigned donor/receiver pair, taking l=l_D chosen in §2. The actual full core factor parameter space is irreducible (product of nonzero factor-vector affine opens). The finitely many projection/avoidance opens from §5, core S/U opens, donor generic slope-fiber opens from §2, and any independently established maximal-rank extra block opens intersect. No need the specialized Vandermonde/matching witnesses for different receivers to have identical core labels at their specializations. They each prove a nonempty property on the same unrestricted full core space. Fix one generic core tuple in the intersection, then fix each donor group's own slopes so that its K_D and projection pi_l satisfy §2. The receiver slopes do NOT enter any donor J_D or K_D because all receiver core vectors are frozen and their first factors absent from donor quotient map. Thus donor relation domain is genuinely fixed during all subsequent choices.

For one donor and its assigned j receivers, process them in any order. Suppose already chosen rows of combined map span V in K_D^*, dim w=(number processed)*delta. Preimage Z=(pi_l^*)^-1(V) inside U_l^* has exact dimension delta+w (pi_l^* surjective, kernel dim delta). Since j delta<=h0, at the next receiver delta+w<=h0. The actual fixed-core receiver avoidance property from §5 guarantees ONE of its finite physical slope choices for which its δ probe row subspace is disjoint from Z, simultaneously all δ rows. Choose those receiver first factors. Now set the one donor-owner tilt component u_{l_D,j}=(0,1) in that receiver plane (or the fixed same coordinate after transposing core B,C; A coordinate unchanged). Choose all other donor-owner tilt components into that receiver zero. CP0806 induced pair map on K_D then has exact dual row span pi_l^*(B_xi), of dimension δ and independent mod V. This follows from literal formula pairing the receiver coker conormal with u_l⊗z_l; partial derivatives are the actual T_{p_l} evaluations and pass through common S because coforms annihilate S. This is not independent arbitrary target-row control; a single genuine physical vector component per assigned receiver suffices because the receiver's own slopes were chosen using the osculating property.

The process gives full rank j delta into that actual receiver direct sum. Other donors use disjoint true relation domains and disjoint assigned receivers; nonassigned pair moves set zero. A donor mark may acquire multiple components (one in each assigned receiver plane), independently allowed by the direct sum of first-axis planes, original own nonzero fixed. Thus actual Phi is grouped into independent donor→assigned receiver blocks with full joint row rank d_Q delta. Receiver first-axis factors for one group do not change any other group's quotient source/coker maps as core frozen. This establishes the simultaneous physical map and independent coefficients. CP0806 exact triangular rank yields all receiver cokers filled, all donor blocks already full, all unmoved extra blocks required full; hence entire projected target filled. Add common a dim S first-axis-arm fiber for full ambient aBC. In particular no unverified external arithmetic or pairwise-only nonzero inference.

This realizes a restricted CP0806 sufficient transfer family, with exact capacity j delta<=h0. It is stronger than just independent local maxima but weaker than full Hom (indeed each pair uses a single owner component after choosing receiver slopes). Failure of this bound is not a defect or necessary condition for all physical transfers. In particular mixed signs with large delta, parity excluded, or too many receiver modes require other proofs. For lower injection this theorem alone generally leaves donor kernel; only use full upper or perfect case as stated.

## 7. Explicit infinite family with both true criticals, separate lower

Take any integer u>=4, set
    a=2u, p=u-2, q=u-1,
    1<=delta<=u-3,
    t=2pq-delta-2,
    B=t+p, C=t+q=B+1,
    ell=B+C-2, D=a+ell.
Then t>=2 and t+1<=B<=C; B>=a for u>=4, strictly sorted except a=B not needed. In fact p>=2,q>=3. Near-balanced C<2B and balanced strict C<(a-1)(B-1). Since p+q=2u-3 and t=2pq-delta-2,
    2BC=(a+ell)t+delta+2.
Continuous expected rank aBC/D = u t + u(delta+2)/D. Because pq=u^2-3u+2,
    pq-1=u(u-3)+1 >=u delta,
    t>= (2u-1)delta,
so ell=2t+2u-5 > u delta. Hence u(delta+2)<D and >0, so
    true m=u*t, true R=u*t+1.
At m every pair owns t, room 2(BC-m)-t ell=delta+2>0; CP0813 same-sign local rank proves true independent lower. At R exactly ONE donor t+1 and u-1 receivers t, receiver room 2(BC-R)-t ell=delta>0 and donor excess ell-delta>0. Gate h0=(t-delta)/2=pq-delta-1 satisfies (u-1)delta<=h0 by pq-1>=u delta. Parity t-delta even, p+q odd. Generic core dimension gate R-1<=(B-1)(C-1) holds, e.g. R-1=u t <=B C*2/3? Direct algebra: u<=B/2 since B>=a; t<=C-1, so u t<=(B/2)(C-1)<=(B-1)(C-1). Also R<=BC. Thus every stated gate verified analytically. The new actual osculating transfer proves true full ceiling, CP0813 proves lower, all positive ranks follow by adding/deleting marks. No prior V24 ceiling consumed. This infinite family overlaps previously accepted strict paper upper and accepted CP0813 same-sign lower, and min>=161 already known in prior project proof; no assertion every member was previously unresolved, and no double credit. It provides a direct proof of the mixed-sign upper within this family for arbitrary even minimum, including intermediate min 8..160. Same-sign upper in this pair split fails because t+1 required in each pair but R=u t+1<u(t+1).

One illustration u=4,delta=1 yields (a,B,C)=(8,11,12), t=9, ell=21, R=37, m=36, H=95, donor K dim20, three receiver cokers each1, h0=4. The proof below may be replayed with one fixed actual core factor witness and single owner tilt yielding actual Phi rank3 and ambient rank1056. This replay is an illustration, not basis of the all-parameter theorem; no finite family scan.

## Source and scope locks

- CP0806 immutable 445979f3690c191449ba24a6268b476daaa1f377, AOP/Research/2026-12-29/Checkpoints/0806/PROOF.md SHA256 472be6c93ca68866553313d976ca308b7c8111393c7ba1d0eb9a6e49f4985390, independent audit SHA7e785f86bc6eea45be1ace9ebf2e63f6daf9a0671e8231f2d38077fff1786805. Use exact §§1-2 one-sided common-core Schur, no full-Hom assumption.
- CP0813 immutable 06d1b8964a768d493e4f1114fd8f184264c9cbad, same research directory Checkpoints/0813/PROOF.md SHA256 87eba4a70be7b7f56f5b49ab4fa7acb9392cb54b270d55acb81518b8c513f687, independent audit SHA02dbf9d28813faf54cf066c613f8b9b029763460d6706baba58cbf2c43b4d1c0. Exact binary mixed rank and matching local conormal.
- CP0818 immutable ed39ee30228f8ba6baa9b366eb9a3bc77681e457, odd singleton/axis symmetric extension only when separately full.
- Standard algebraic geometry only for proper projection of closed incidence from the projective Grassmannian (projectivity of Gr, closedness of projective projection); Wronskian nonvanishing proved explicitly in §5. No unverified dimension estimate, external computation or Lean axiom used for the mathematical argument.
Independent mathematical audit requested. No H3 changes, no Lean certification, no official submission.
