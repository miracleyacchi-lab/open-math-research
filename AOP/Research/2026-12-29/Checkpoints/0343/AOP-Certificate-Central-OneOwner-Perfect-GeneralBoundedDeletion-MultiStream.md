# Actual central one-owner perfect rank with arbitrary bounded deletion count by multi-stream control

This generalizes the one- and two-deletion cyclic-control proofs. It uses R deficient paired slots and R−1 actual extra radial deletions to split the dual recurrence into R independent streams. The exact rowwise transport construction and actual owner outputs kill all free tokens. No arbitrary mixed density is asserted beyond the displayed R gate.

## 1. Statement

Let W be a physical product of at least two nontrivial factors with an even physical factor, M=2q_0, w=sum projective dimensions, C=w−1≥1. Choose integers
   2≤R≤q_0−1,   n≥5R,   gcd(n,R)=1,
   P=q_0 n+R,   H=(q_0−1)n−R≥C.
With B dimension m assume the literal perfect count Q=q_0m−(R m+C)/n>0 integer. Put r_0=n+C and
   d=(R m+r_0)/n.
Assume d≥8R(r_0+C+2), a sufficient large-m gate. Then the physical one-owner mixed span with P−1 external B fibers and Q−1 external A fibers is full. No condition gcd(n,q_0) is needed. Its external A count is α=Q−1=q_0 m−d. Note d<m under n≥5R and the large-m gate.

## 2. Old actual graph and deletion thresholds

Use full physical half T graph and D the Fourier q_0-th root of the forward A cycle K_A from AOP-Certificate-Central-SingleDeletion-RootOfCycle-AllWidth-Addendum.md. The q_0 n true graph eigenmarks give exact quotient E_z A with e_z a↦E_{z+1 mod q_0} D a. The rotated endpoints old1 and old0 differ in a lower physical digit; choose actual coordinate E0 a0 as owner (one extra radial deletion). Its true A residual E0 A modulo a0 and W-neighbor directions E_z a0 and E_{z+1}D a0, z+1≠0, are independent as in that source.

Choose R time segments using
   L_i=floor(i n/R), i=0,...,R; ℓ_i=L_i−L_(i−1)≥5.
Define target token dimensions f_1=ℓ_1+1, f_i=ℓ_i for 2≤i<R, f_R=ℓ_R−1+C. Their sum is r_0. For each internal boundary i=1,...,R−1 put
   D_i=i m + Σ_(a≤i) f_a − L_i d = i m+L_i+1−L_i d.
Using Rm=n(d−1)−C, write
   D_i=θ_i(d−1)+1−i C/R, where θ_i is the fractional part of i n/R.
Coprimality means θ_i are all distinct j/R in (0,1). The bound |D_i−θ_i d|≤C+2 and our large d imply all D_i lie strictly in (0,d) and any two, and each from the endpoints, are separated by more than 2r_0+1. They are integers from their original formula.

Sort these R−1 thresholds as Δ_1<...<Δ_(R−1), with Δ_0=0,Δ_R=d, and set d_z=Δ_(z+1)−Δ_z for z=0,...,R−1. All d_z>2r_0+1, sum d. The symbol D_i denotes a time-associated threshold, not the A operator D; Δ_j is its sorted value. At each internal time L_i, let j_i be the unique slot index 1≤j_i≤R−1 with Δ_(j_i)=D_i. Add an actual external B radial
   E_(j_i) ⊗ D^(j_i) a_(L_i).
These R−1 additional radials belong to distinct nonzero E slots, hence are independent modulo the graph and initial owner deletion. They do not remove any true owner residual directions. In their slot the only possible owner W directions are a0 and D a0; the added A vector is independent of their span. Indeed in the D Fourier eigenbasis, a0, D a0, D^j a_t have coefficient sequences proportional respectively to 1, δ_l, δ_l^(q_0 t+j), with δ_l=exp(2π i l/(n q_0)). Their three exponents are distinct modulo n q_0 when 1≤t=L_i<n, 1≤j≤R−1<q_0. Vandermonde on the first three l proves independence. The true A-arm in E0 is unchanged.

Thus these are precisely P=q_0 n+R independent actual old radial marks. The one true owner residual tangent has rank n+C and the stated directions. In dual coordinates f_z:A→B^*, the deleted radial row conditions are
   f_0(a0)=0,  f_(j_i)(D^(j_i)a_(L_i))=0 for every internal i.
The owner's remaining true directions impose scalar annihilator outputs with one actual B vector b0: f_0(a_t)(b0)=0 for t≠0, and the E/e W-neighbor outputs at the indicated slots and A vectors.

## 3. External packet and exact multi-control recurrence

Use m−d_z external A fibers at each slot z<R, with B labels in a chosen (m−d_z)-dimensional subspace L_z, and W labels E_z+λe_z, λ the eigenvalues of a transport T_z on L_z. For all z≥R use m such fibers with transport on full B. Their total count q_0m−d=α is exact. As in the earlier control proof, first use arbitrary invertible transport matrices on the fixed spaces as a rank-minor specialization. Perturb at the end to simple-spectrum invertible operators, then their eigenbasis columns are exactly genuine pure labels E_z+λe_z (the paired physical factor alone varies). All other old labels stay genuine throughout.

Let T_z^* denote algebraic dual. At full slots z≥R the annihilation equations are f_z(a)+T_z^* f_(z+1)(D a)=0, with z cyclic. Put R_z=T_z^*...T_(q_0−1)^*, R_(q_0)=I; full elimination gives
   f_z(a)=(-1)^(q_0−z) R_z f_0(D^(q_0−z)a).
At deficient slots extend T_z to invertible M_z on B preserving L_z, let K_z=ann(L_z). The same equation holds modulo K_z.

On B^* coordinates 0,...,m−1 let S be the cyclic shift by d. Partition the initial block [0,d−1] in REVERSE control order: K'_z is the coordinate subspace on
   [d−Δ_(z+1), d−Δ_z−1], z=0,...,R−1.
Thus the sum of first j control blocks is exactly the LAST Δ_j coordinates of the initial d-block.

Let A_0=I and A_z=M_0^* ... M_(z−1)^* on B^*. Choose K_z=A_z^{-1} S^{-1}K'_z, hence L_z=ann(K_z), and choose each M_z preserving this L_z sequentially as detailed in §5. Choose first full suffix R_R=(-1)^q_0 A_R^{-1} S^{-1}. (Other full suffix maps available freely.) Put F_t=f_0(a_t), F_0=F_n=0 from the owner deletion. Define intermediate normalized covectors
   G_(z,t)=(-1)^z A_z f_z(D^z a_t),  0≤z≤R.
The deficient equations give
   G_(z+1,t)=G_(z,t)+S^{-1}U^z_t,   U^z_t∈K'_z.
Since G_(0,t)=F_t and full elimination gives G_(R,t)=S^{-1}F_(t+1), exactly
   F_(t+1)=S F_t+Σ_(z<R) U^z_t.
The additional radial deletion at slot j_i,time L_i is precisely G_(j_i,L_i)=0. Equivalently
   F_(L_i)=−S^{-1}Σ_(z<j_i)U^z_(L_i),
   F_(L_i+1)=Σ_(z≥j_i)U^z_(L_i).
Thus the first state at a deletion belongs to the last D_i coordinates of B^*, and the next state belongs to the first d−D_i coordinates of the initial block. The old radial deletion is not replaced by an arbitrary boundary rule; these are its literal dual equations.

## 4. Exact split into R streams and disjoint supports

Denote the total control vector U_t=Σ U^z_t in first d-coordinate block. Segment i between consecutive deletion times has length ℓ_i. At its start after preceding deletion, initial control may use the FIRST d−D_(i−1) positions (set D_0=0); at subsequent ordinary times full d control blocks available. At end (i<R) its state must lie in the last D_i positions of B^*. The recurrence unrolled to this end uses consecutive initial coordinate positions of total length
   ℒ_i=ℓ_i d−D_(i−1) = m+f_i−D_i.
For the first segment this statement means the t0 control starts in the full initial d-block; for later segments its initial control is F_(L_(i−1)+1) in the stated complementary prefix, followed by ordinary controls. Shift by d puts these into consecutive disjoint coordinate intervals, with the initial control the highest partial block. Since D_i>f_i and d−D_(i−1)>f_i, we have ℒ_i<m with intersection of this interval [0,ℒ_i−1] and the last D_i coords of B^* exactly f_i positions at its upper end. Hence ALL ordinary controls in this segment vanish, except the allowed initial token V_i in the LAST f_i coordinates of first d−D_(i−1) block. It is carried to end by powers of S. At deletion time, the early controls uniquely cancel its end state and the remaining controls are the next segment's initial control; no hidden additional degrees of freedom.

For final segment i=R the end condition F_n=0 (owner deleted). Its total shifted control length is ℒ_R=ℓ_R d−D_(R−1)=m+f_R. Thus only overlap is the last f_R positions wrapping to the initial first f_R positions. This forces the initial token V_R in last f_R coords of its allowed starting prefix, all intermediate ordinary controls zero, and the final cancelling negative in first f_R positions of K' (which lie in K'_(R−1) since d_(R−1)>2r_0+1). Exactly f_R free parameters remain.

For each nonfinal segment i the ordinary states are F_(L_(i−1)+s)=S^(s−1)V_i, s=1,...,ℓ_i. Final segment has s=1,...,ℓ_R−1. Thus ALL annihilator candidates are determined by the R tokens V_i of total dimension r_0. The state supports are pairwise disjoint coordinate intervals: in each d-block, segment i occupies offsets
   [d−D_(i−1)−f_i, d−D_(i−1)−1].
The D_(i−1) are distinct (including 0) with gaps>2r_0+1, so these intervals disjoint. No ordinary state wraps: nonfinal end support lies below m, final last state ends below m since length m+f_R−d<m. Only the final state of each segment lies in the last d-coordinate block of B^*: for nonfinal i it is the first f_i coords of S^{-1}K'_(j_i−1) at threshold D_i, and for final it is first f_R coords of S^{-1}K'_(R−1). Penultimate states end below m−d because D_i>f_i. Hence each tail control block contains at most one such end support.

For fixed deficient z with 1≤z<R, the intermediate G_(z,t) supports are also pairwise disjoint when nonzero:
- at t=0, G_(z,0)=S^{-1}V_1, in last f_1 coords of tail control block K'_0 shifted;
- at an internal deletion time L_i corresponding to slot j_i, its end state lies in S^{-1}K'_(j_i−1), and exactly that previous control block cancels it; the next initial token V_(i+1) lies in last f_(i+1) coords of K'_(j_i). Thus G_(z,L_i)=F_(L_i) if z<j_i, zero if z=j_i, and S^{-1}V_(i+1) if z>j_i;
- at all other times G_(z,t)=F_t (final cancelling control is in K'_(R−1), outside the first z blocks).
This gives disjoint supports because each replacement occupies the last few coords of a UNIQUE shifted tail block, while any ordinary end state in that block is at its first few coords; their lengths ≤r_0 and each d_z>2r_0+1. Initial replacement uses only block0, no internal replacement does. In particular in EVERY tail block S^{-1}K'_z there are unused coordinates, outside all these G supports (at most a first and last interval of total length≤2r_0). The ordinary F supports also leave unused coords in every tail block. For the shifted states S^{-1}F_t, only the first state of each segment wraps to its respective tail block (all others shift below m−d), one interval per distinct block, so unused coordinates also exist for that family.

## 5. Select actual owner detectors and compatible transports

The first n−1 owner A outputs are F_t(b0)=0. Their disjoint supports allow b0 to assign any independent coordinate detector in the corresponding V_i at each time. For each segment i<R allocate exactly ℓ_i different detectors, and for the last ℓ_R−1, leaving precisely ONE unused detector on V_1 and C unused on V_R; middle segments have none unused. Choose additionally b0 nonzero on an unused coordinate in S^{-1}K'_0, ensuring its pairing there nonzero. This does not change any assigned output.

For a slot 1≤z<R define b_z=(A_z^{-1})^vee b0, where vee is transpose to the primal B. The two possible W-neighbor outputs there (one E-neighbor at A=a0, one e-neighbor at A=D a0) are, up to sign, evaluations of the intermediate map G_z on D^{-z}a0 and D^(1−z)a0 at b_z. This follows immediately from the definition of G_(z,t), extended linearly over A. For z1 the e0 neighbor ALWAYS exists and evaluates G_(1,0)=S^{-1}V_1. Assign this the one remaining first-stream detector. Its E-neighbor if present uses D^{-1}a0, whose coefficients all nonzero (root Fourier formula for negative exponent). Any first-stream leakage from the assigned G0 detector can be cancelled via an ordinary first-stream G_(1,1)=F_1, with independent coefficient block and nonzero coefficient. Use an ordinary last-stream state to make this output a chosen unused last-stream detector.

For deficient slots z≥2 the two powers −z,1−z are adjacent nonzero powers strictly between −q_0 and 0. The Fourier coefficients c_t at those powers have every coordinate nonzero and adjacent ratio fractional-linear injective, exactly as in the root-of-cycle source (the same finite geometric sum applies to negative integer powers). Hence on any two distinct time coordinates their coefficient rows have rank2. At each such slot choose the outputs, if present, to be different unused coordinate detectors PURELY on V_R, using ordinary last-segment times L_(R−1)+1,...,n−1. There are ℓ_R−1≥4 such times, G=F at those times with independent disjoint state blocks, so the one/two linear output equations can be assigned arbitrarily by selecting b_z block restrictions. Set all other state-block components zero. Thus all deficient-slot outputs are established, with no unwanted other-stream contributions except the specifically cancelled z1 contribution. At each slot choose also nonzero components of b_z on UNUSED coordinates of BOTH S^{-1}K'_(z−1) and S^{-1}K'_z; these exist by §4 and do not affect any assigned outputs.

At the first full slot z=R the prescribed suffix R_R means W-neighbor outputs are evaluations of S^{-1}f_0(D^(q_0−R)a0) and S^{-1}f_0(D^(q_0−R+1)a0) at b_R=(A_R^{-1})^vee b0, up to signs. Both powers strictly between 0 and q_0 (R≥2). Again their coefficient rows on last ordinary times have rank one/two, and the shifted state blocks disjoint. Assign all occurring outputs distinct unused detectors on V_R, and choose b_R nonzero on an UNUSED coordinate in S^{-1}K'_(R−1) (exists by §4).

These choices of b_z are physically compatible with the deficient transports. Sequentially given A_z and b_z=(A_z^{-1})^vee b0, define K_z=A_z^{-1}S^{-1}K'_z, L_z=ann K_z. The pairing of b0 with K_z is the pairing of b_z with S^{-1}K'_z, nonzero by the chosen unused components. The pairing of A_z^vee b_(z+1) with K_z is the pairing of b_(z+1) with S^{-1}K'_z, also nonzero. Thus both vectors are outside L_z. Choose invertible M_z preserving L_z and mapping A_z^vee b_(z+1) to b0 (extend bases of L_z by these vectors). Then A_(z+1)=A_z M_z^* gives exactly b_(z+1)=(A_(z+1)^{-1})^vee b0. This proves simultaneous existence for all prescribed b vectors, without arbitrary independent dual transformations conflicting with actual L_z. Fix R_R as above.

For later full slots z>R choose arbitrary nonzero b_z to be R_z^vee b0, and choose invertible suffix R_z realizing it. Their W outputs are the adjacent positive Fourier coefficient combinations with powers q_0−z,q_0−z+1 strictly below q_0, evaluated on the disjoint F_t blocks. Assign any occurring outputs to distinct remaining unused detectors on V_R using last ordinary times as before. The suffix choices are otherwise free and determine actual full transport matrices by R_z R_(z+1)^{-1}. The coefficient rank assertions in all these steps are direct from the finite geometric Fourier formula of the root-of-cycle source: for adjacent nonzero powers with absolute value less than q_0 the two ratios are fractional-linear injective, so restricting to any two distinct t gives rank2.

There are exactly C+1 W-neighbor outputs, one assigned to remaining first detector and C to the remaining last-stream detectors. Together with n−1 A outputs this imposes r_0 independent coordinate detectors on the disjoint token spaces, so all V_i=0. The recurrence gives all F_t,G_(z,t) zero, and full elimination gives every f_z zero. Thus actual required dual annihilator vanishes at these transports.

As in the previous control proof, a nonzero full-rank minor of the packet plus the actual owner span holds in the arbitrary transport matrix parameters with fixed chosen L_z and b0. Perturb within the product of invertible matrices on those fixed spaces to the dense simple-spectrum opens; the rank minor remains nonzero on their intersection. At that specialization take each transport eigenbasis for its input columns. This is exactly the genuine physical external labels E_z+λe_z with actual B eigenvectors and original A-velocity columns. Consequently the full mixed perfect rank is proved by actual labels (the intermediate recurrence was a specialization proving a polynomial minor, not an assumed physical arbitrary matrix).

## 6. Scope and pure transfer

The local density P/n=q_0+R/n is genuinely central for R≤q_0−1 and n≥5R, for every chosen even core under the stated H and congruence gates. Whenever the additional arithmetic of AOP-Certificate-Pure-OneMissingCell-AbstractSeedGate-DenseC1C2-Aspects.md holds (e.g. gcd(P,M)|C since gcd(P,n)=gcd(R,n)=1), that pure adjacent-critical affine transfer applies verbatim for large m. We have not claimed arbitrary R≥q_0, arbitrary n/R, or arbitrary deletion patterns. There is no inference of all aspects or general AOP. No numerical scan, Lean or novelty-priority claim.
