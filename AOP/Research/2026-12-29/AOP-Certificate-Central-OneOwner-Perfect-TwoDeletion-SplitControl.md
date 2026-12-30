# Central one-owner perfect mixed rank with two deletions and a split cyclic control

This advances the actual control theorem from P=q_0 n+1 to P=q_0 n+2 in a large-width central family. The second deletion imposes an exact boundary separating two token streams; both are killed by the true owner tangent. No general multiple-deletion theorem is asserted.

## 1. Literal hypotheses and counts

Let W be a physical even core with at least two nontrivial factors, M=2q_0, q_0≥3, w projective dimension sum, C=w−1≥1. Let A width n=2ℓ+1 with integer ℓ≥3 (so n≥7). Put
   P=q_0 n+2, H=(q_0−1)n−2,
and require H≥C, P>0. With B width m assume the integer perfect count Q=q_0m−(2m+C)/n>0. Let r=n+C and
   d=(2m+r)/n, d_0=(d+1−C)/2, d_1=(d−1+C)/2.
By the integer count d is integer of parity 1+C (since n odd and n d=2m+n+C). Hence d_0,d_1 integers summing d. Impose d≥4r, a sufficient large-m gate; then both d_i positive, less than m, and all inequalities used below hold. The actual claim is full rank for one true owner, P−1 external B fibers and Q−1 external A fibers. Exact count α=Q−1=q_0 m−d.

## 2. Old physical graph and two actual deletions

Use the full half Fourier T graph and the q_0-th root D of the forward A cycle K_A of AOP-Certificate-Central-SingleDeletion-RootOfCycle-AllWidth-Addendum.md. Thus D^{q_0}a_t=a_{t+1}, and the coordinates of D^j a0 for 0<j<q_0 are the explicit nonzero Fourier geometric-sum coefficients from that source. D^{-1}a0 also has every coefficient nonzero by the same formula at j=−1. Adjacent powers strictly between 0 and q_0 have coefficient row ratios injective in coordinate index.

The q_0 n actual pure graph eigenmarks give exact quotient E_z A, e_z a→E_{z+1}D a, with full selected half words rotated so E0 and E_(q_0−1) differ in a lower digit. Add actual coordinate E0 a0 as the owner radial, and one further actual external B radial mark E1⊗D a_ℓ. These are independent modulo the graph because they lie in different E slots. The owner A-arm in E0 A is unaffected. In slot E1 the possible true W-neighbor directions are E1 a0 and E1 D a0; the extra deleted row E1 D a_ℓ is independent of their span: D a_ℓ,D a0 independent, and D^{-1}a0 has every coordinate nonzero, hence not in the span of a0,a_ℓ (n≥3). All other slot directions unchanged. The predecessor e_(q_0−1) is not a W neighbor, as before. Thus after the two actual radial deletions the genuine owner residual tangent has rank n+C. It consists of A directions E0 a_t, t≠0, the E-half W neighbors E_z a0, and e-half neighbors E_{z+1}D a0, z+1≠0.

Choose the actual owner B label b_0 as below. A dual annihilator of the retained polynomial-free graph quotient is a family f_z:A→B^* with
   f_0(a0)=0, f_1(D a_ℓ)=0
as full covector equations (the two deleted radials), and scalar owner puncture evaluations f_z(a)(b_0)=0 at all the specified n+C genuine owner directions. We prove the actual external packet kills every such annihilator.

## 3. External labels and exact two-control recurrence

For z≥2 use m external A fibers with genuine W labels E_z+λ e_z and B eigenbasis of a transport T_z on all B. For z0 use m−d_0 fibers with such labels and B eigenbasis on L_0⊂B; for z1 use m−d_1 fibers with eigenbasis on L_1⊂B. Their total count q_0m−d is exactly α. As in the prior proof, initially permit arbitrary invertible transports on fixed L_0,L_1 and full B slots as a rank-minor specialization. On choosing diagonalizable transports at the end, these columns are genuinely pure in the eigenbasis. All W labels E_z+λe_z are actual pure within the paired factor.

At full z≥2 the dual equations are f_z(a)+T_z^* f_{z+1}(D a)=0. Write R_z=T_z^*...T_(q_0−1)^*, R_(q_0)=I, so f_z(a)=(-1)^(q_0−z) R_z f_0(D^(q_0−z)a). Extend the deficient T_i to invertible M_i on B preserving L_i, i=0,1, and write K_i=ann(L_i)⊂B^*. Then their equations are the respective restrictions of f_0(a)+M_0^* f_1(Da) and f_1(a)+M_1^*f_2(Da) being in K_0,K_1.

Take B^* coordinate basis 0,...,m−1; S its cyclic shift by d. Let K_0' be the LAST d_0-coordinate subspace of the initial block [0,d−1], K_1' the FIRST d_1-coordinate subspace there. Set K_0=S^{-1}K_0' and L_0=ann(K_0). Choose M_0 preserving L_0 as below. Set K_1=(M_0^*)^{-1}S^{-1}K_1', L_1=ann(K_1), and choose M_1 preserving L_1 below. Fix the first full suffix
   R_2=(-1)^(q_0−2) (M_1^*)^{-1}(M_0^*)^{-1} S^{-1}.
Other R_z z≥3 will be freely chosen invertible suffixes, thereby determining the full T_z by successive ratios.

Writing F_t=f_0(a_t) with F_0=F_n=0, the z1 relation at Da_t implies
   M_0^*f_1(Da_t)+S^{-1}F_(t+1) ∈ M_0^* K_1.
Combining z0 there yields the exact recurrence
   F_(t+1)=S F_t+U^0_t+U^1_t,  U^i_t∈K_i'.
The same equations give
   M_0^* f_1(Da_t)=−F_t−S^{-1}U^0_t.
In particular the second deleted radial f_1(Da_ℓ)=0 asserts F_ℓ=−S^{-1}U^0_ℓ∈K_0. Thus F_(ℓ+1)=U^1_ℓ.

## 4. Exact split token streams

Set f=ℓ+1 and g=ℓ+C, so f+g=n+C=r. The counts give
   ℓ d−m+d_0=f,
   ℓ d+d_1−m=g.
Our large-d gate ensures ℓ d<m, d_0≥f, d_1≥g, and strict separation of all supports described below.

Before the deletion boundary,
   F_ℓ = Σ_{t=0}^{ℓ−1} S^(ℓ−1−t)(U^0_t+U^1_t).
These ℓ shifted initial d-blocks are consecutive disjoint coordinates [0,ℓ d−1] (no wrap because ℓd<m). The boundary F_ℓ∈K_0 requires support in their overlap with last d_0 coordinates [m−d_0,m−1]. That intersection consists of exactly the LAST f coordinates of the highest block, by ℓd−m+d_0=f. Consequently all controls for t=1,...,ℓ−1 vanish; at t0 the only remaining control is U_0=U^0_0 supported in last f positions of K_0' (since f≤d_0). The first stream states are
   F_t=S^(t−1)U_0,   1≤t≤ℓ.
At the boundary U^0_ℓ=−S F_ℓ is determined, and F_(ℓ+1)=U^1_ℓ is independent of this first stream.

For the second stream the end equation is
   F_n=S^ℓ U^1_ℓ + Σ_{t=ℓ+1}^{n−1} S^(n−1−t)(U^0_t+U^1_t)=0.
The ℓ full blocks in the sum cover [0,ℓ d−1], and the initial partial highest block adds the first d_1 positions of block ℓ. The total ℓd+d_1=m+g consecutive positions wrap exactly g back to the first block. Thus the only overlap is between that highest partial block's last g coordinates and the first block's first g coordinates. It follows that V=U^1_ℓ is supported on last g coordinates of K_1', all controls at t=ℓ+1,...,n−2 vanish, and the final cancelling control at t=n−1 lies in first g coordinates of K_1' (so U^0_(n−1)=0). The second stream states are
   F_(ℓ+s)=S^(s−1)V,   1≤s≤ℓ.
Hence every annihilator is determined by U_0,V of dimensions f,g. Their total r is precisely the number of owner punctuation constraints.

The first stream state supports lie at [s d−f,s d−1], s=1,...,ℓ. The second lie at [(s−1)d+d_1−g,(s−1)d+d_1−1], s=1,...,ℓ. They are all pairwise disjoint: in each d-block the second ends at d_1−1 and the first begins at d−f, with d_0≥f. The last first state lies in K_0, and the last second state lies in the initial g coordinates of S^{-1} K_1', because m=ℓd+d_1−g. Likewise all shifted state blocks S^{-1}F_t are pairwise disjoint. The additional S^{-1}U_0 support is the last f coordinates of B^*, disjoint from all original state blocks (m−ℓd=(d−r)/2>f from the large-d gate).

## 5. True owner outputs: independent detector allocation

At z0 the owner A constraints are F_t(b_0)=0 for t=1,...,n−1. By the disjoint supports above, choose b_0 to impose ℓ distinct coordinate detector forms on U_0 (one at each first-stream state), and ℓ distinct detector forms on V (one at each second-stream state). Allocate their coordinates so one detector remains unused in the f-dimensional first token space and C remain unused in the g-dimensional second token space. Last first state lies in K_0, so b_0∉L_0.

At z1 let b'_0=M_0^{-1} b_0. To analyze its actual W-neighbor outputs put G_t=F_t+S^{-1}U^0_t. Above we proved G_0=S^{-1}U_0, G_t=F_t for 1≤t≤ℓ−1, G_ℓ=0, and G_t=F_t for ℓ+1≤t≤n−1. Their nonzero state blocks are pairwise disjoint. The genuine e0 neighbor supplies the z1 output f_1(D a0)(b_0)=−G_0(b'_0). Assign this exactly the one remaining detector on U_0. It is nonzero on the last f coords of K_0, so b'_0∉L_0. If E1 is also an owner W neighbor, its z1 output is f_1(a0)(b_0), equivalently minus the linear combination of G_t evaluated at b'_0 with the coefficients of D^{-1}a0. Every coefficient is nonzero. Choose b'_0 so this output is purely an unused detector on V, with nonzero coefficient coming from the LAST second-stream state F_(n−1). Any unwanted contribution from G_0 to this combination can be cancelled using G_1 (available since ℓ≥3) by assigning its independent block appropriately; and choose the other first-stream block contributions zero. Thus this additional output is the desired second-stream detector. If E1 is not a neighbor, we may freely set a nonzero coefficient on last second-stream block without imposing that output. In either case b'_0 is nonzero on S^{-1}K_1' because that block lies there.

Choose now invertible M_0 preserving L_0 with M_0 b'_0=b_0 (both outside L_0). This defines K_1=(M_0^*)^{-1}S^{-1}K_1' as in §3. We have b_0∉L_1: its pairing with K_1 equals the pairing of b'_0 with S^{-1}K_1', just proved nonzero.

At z2 the suffix R_2 is constrained. Let b''_0=M_0^{-1}M_1^{-1} b_0, to be selected before M_1. Substituting R_2 into full elimination, the two possible actual W-neighbor outputs are, up to sign, the linear combinations of (S^{-1}F_t)(b''_0) with coefficients of D^(q_0−2)a0 and D^(q_0−1)a0. Both powers strictly between 0 and q_0. Their rows restricted to any at least two distinct t are independent by the explicit adjacent Fourier ratio property. In particular the ℓ second-stream times t=ℓ+1,...,n−1 suffice (ℓ≥3). The S^{-1}F_t blocks are disjoint, so choose b''_0 to realize each occurring output as a different unused detector purely on V, setting first-stream terms zero. Additionally require b''_0 nonzero on S^{-1}K_1': its shifted first second-stream block S^{-1}F_(ℓ+1) lies there. We can ensure a nonzero component on that block by adding a nullspace coefficient vector to the one/two output row equations: the other ℓ−1 (at least two) second-stream columns already span their required output space, so the coefficient at that first state can be varied freely while preserving outputs. If no outputs occur at z2, simply choose a nonzero component there. This establishes M_0 b''_0∉L_1 because its evaluation on K_1 equals b''_0 on S^{-1}K_1'. Both this vector and b_0 are outside L_1. Choose invertible M_1 preserving L_1 with M_1(M_0 b''_0)=b_0, thereby realizing the prescribed b''_0. Fix R_2 as in §3. These requirements are all compatible with the earlier M_0 choice.

For every z≥3 choose its suffix R_z with arbitrary transpose image b_z=R_z^vee b_0. The actual W constraints are coefficient combinations of F_t(b_z) with powers D^(q_0−z) and D^(q_0−z+1) a0, if their respective neighbors occur. The same adjacent Fourier independence on the ℓ second-stream times allows any one/two output functionals, purely on V by choosing b_z block restrictions. Allocate all remaining unused coordinate detectors on V to these outputs. Choose nonzero b_z and invertible suffix maps realizing them; when no outputs occur choose any such suffix. These choices do not disturb R_2, and full T_z follow by suffix ratios.

There are w=C+1 W-neighbor punctures; exactly one (e0) was assigned to the first stream and all other C to the second, after the ℓ A-arm detectors in each. Thus all f+g=r coordinates of U_0,V are forced zero. The exact recurrence, boundary conditions and full elimination give every f_z=0. Therefore the projected packet plus actual owner tangent spans all retained rows for these constructed invertible transport matrices.

Finally the full rank nonzero-minor condition is open in the transports on their fixed spaces B,L_0,L_1. Intersect with their dense open simple-eigenvalue invertible loci, independently perturbing each operator if needed; the dual recurrence was used only to witness a nonzero minor and need not survive that perturbation. Changing each fiber's input basis to the transport eigenbasis yields precisely the actual pure W labels E_z+λe_z with genuine B eigenvectors. All old graph marks, extra radial deletion, owner and its true tangent remain fixed. This proves exact mixed perfect rank at the displayed P=q_0 n+2.

## 6. Scope

Here q_0≥3 is essential to our two-deficient-slot construction (there must be at least one free full suffix). Odd n and the stated m congruence/large gate were used for exact half split; no even n generalization asserted. The pure adjacent-critical one-missing-cell transfer applies when its additional arithmetic gates hold (in particular gcd(p,M)|C for reduced p/n=p/n with gcd(n,2)=1), and all source local H/density conditions checked. This is again a genuinely central local perfect family, not a claim of every mixed P or general AOP. No Lean or publication-priority claim.
