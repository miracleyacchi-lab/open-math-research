# Remove cyclic-index coprimality and n>half support from central single-deletion perfect theorem

This strengthens AOP-Certificate-Central-OneOwner-Perfect-SingleDeletion-CyclicControl.md. Keep its exact physical core W, M=2q_0, C=w−1, counts P=q_0 n+1, H=(q_0−1)n−1, Q=q_0 m−(m+C)/n, r=n+C, d_0=(m+r)/n integer with d_0≥2r. The new width gate is simply n≥3 (and H≥C for the stated owner rank, automatic for the nontrivial even cores in the earlier theorem). Neither gcd(n,q_0)=1 nor n>q_0 is needed. The key is to choose D as a q_0-th root of a forward A cycle rather than D itself a cyclic permutation.

## 1. Actual graph and spectral root

Use the same full physical half graph T with rotated endpoints old1/old0 differing in one lower physical digit. On A basis a_t, t=0,...,n−1, let K_A be the FORWARD cycle K_A a_t=a_{t+1 mod n}. Put λ_j=exp(2π i j/n), and corresponding Fourier eigenbasis v_j=Σ_t λ_j^{-t}a_t. Define D on v_j by δ_j=exp(2π i j/(n q_0)). Its eigenvalues are distinct and nonzero, and D^{q_0}=K_A. Thus the same q_0 n genuine physical graph eigenmarks realize the exact operator T⊗D. There are no links.

For later use, the coordinates of D^ℓ a_0 are, for 0<ℓ<q_0,
   c_t^(ℓ)=(1−exp(2π i ℓ/q_0)) /
      (n[1−exp(2π i(ℓ/q_0−t)/n)]).
This follows by a finite geometric sum of the Fourier eigenbasis formula. Every coordinate is nonzero. For adjacent ℓ,ℓ+1 strictly below q_0, the ratio c_t^(ℓ)/c_t^(ℓ+1) is a nonconstant fractional-linear function of exp(−2π i t/n), with denominators nonzero at these nodes; it is injective on the distinct nodes. Indeed its two linear denominator parameters differ, and the common scalar numerator ratio is nonzero. Consequently the two coefficient rows restricted to t=1,...,n−1 are independent when n≥3 (any two different t give a nonzero minor). Also D^{q_0}a_0=a_1.

Designate the same additional actual coordinate pure radial E_0 a_0 as owner. After the graph quotient, its A-arm and all E-half W neighbors are exactly as before. Its e-neighbor in slot E_z projects to E_{z+1} D a_0. As before none projects into E_0 because the predecessor coordinate e_{q_0−1} is not a Hamming neighbor. Distinct e-neighbors project into distinct E slots, and in any slot their D a_0 vector is independent of a_0 (all its coordinates nonzero, n≥3). Hence the true residual owner tangent has rank n+C, with A contributions E_0 A modulo the deleted radial, E-half W contributions E_z a_0, and e-half W contributions E_{z+1} D a_0. This is now an actual subspace not necessarily coordinate in its A directions.

## 2. Exact dual recurrence without following a product permutation

Use exactly the external A-edge packet counts and operators of the earlier source: m fibers at every E_z+λ e_z for z≥1, m−d_0 at z0 with B subspace L_0. At first permit arbitrary invertible transport operators as a rank-minor specialization, perturb to diagonalizable and take eigenbases at the end. Let an annihilator be linear maps f_z:A→B^* describing the dual of the retained E_z A⊗B rows (extend by zero on deleted E_0 a_0, so f_0(a_0)=0). At full edge z≥1 the exact equation is
   f_z(a)+T_z^* f_{z+1}(D a)=0 for all a∈A,
with z+1 cyclic. At deficient edge z0 it is its restriction to L_0. Extend T_0 to M_0 preserving L_0, let K=ann L_0, choose the same B dual shift S by d_0, K'=first d_0 coords, K=S^{-1}K'. Put suffix maps R_z=T_z^*...T_{q_0−1}^*, R_{q_0}=I. Eliminating full edges gives
   f_z(a)=(-1)^(q_0−z) R_z f_0(D^(q_0−z) a)  (z≥1).
Set R_1=(-1)^q_0 (M_0^*)^{-1} S^{-1}. The deficient condition now becomes exactly
   f_0(a)−S^{-1}f_0(K_A a)∈K.
Set F_t=f_0(a_t), F_n=F_0=0 by the deleted radial. Thus
   F_{t+1}=S F_t+U_t, U_t∈K'.
This is IDENTICALLY the old cyclic control recurrence, for every n, with no need for a product cycle on (z,s). Because m=n d_0−r and d_0≥2r, the same disjoint control blocks prove U_t=0 for t=1,...,n−2, U_0∈K_0 (last r coordinates of K'), U_{n−1} uniquely its cancelling shift, and F_t=S^{t−1}U_0 for t=1,...,n−1. State blocks pairwise disjoint, last block in K, and S^{-1}K_0 is the disjoint last r block of K.

## 3. Every actual owner direction provides an independent detector

The z0 A-arm constraints are F_t(b_0)=0 for t=1,...,n−1. As before select their pairwise disjoint coordinate state blocks to obtain n−1 different coordinate detector forms on U_0. Last such block inside K ensures b_0∉L_0.

At each z≥1 there is at most one E-half owner W neighbor (if E_z is an actual Hamming neighbor) and at most one e-half owner W neighbor in that projected slot (if e_{z−1} is a neighbor). Their puncture constraints are evaluations of f_z(a_0) and f_z(D a_0) respectively at b_0. We handle them jointly:

For z≥2 set ℓ=q_0−z≥1 and b_z the transpose of R_z applied to b_0. The two possible constraints, dropping common sign, are
   Σ_{t=1}^{n−1} c_t^(ℓ) F_t(b_z)=0,
   Σ_{t=1}^{n−1} c_t^(ℓ+1) F_t(b_z)=0.
Both ℓ and ℓ+1 are strictly below q_0. If both occur their displayed coefficient rows have rank2 by §1; if only one, its row is nonzero. The individual linear forms F_t(b_z) on U_0 can be prescribed arbitrarily and independently by selecting b_z coefficients on the disjoint state blocks. Therefore solve the one- or two-row linear system to make the occurring outputs ANY assigned coordinate detector(s) on U_0. Assign distinct not-yet-used detectors to them. Choose a nonzero b_z realizing these coefficients (when no puncture simply take any nonzero vector). Since b_0 and b_z nonzero, an invertible suffix map R_z realizing that transpose image is available independently for each z≥2.

For z=1 set b'_0=M_0^{-1}b_0 in B. The two possible constraints use the same suffix R_1 and hence, up to scalar, evaluate S^{-1} f_0(D^{q_0−1} a_0) and S^{-1} f_0(D^{q_0} a_0) at b'_0. The second ALWAYS occurs (e_0 is the genuine paired factor neighbor) and equals (S^{-1} F_1)(b'_0), because D^{q_0}a_0=a_1. The first if present is Σ_{t=1}^{n−1} c_t^(q_0−1)(S^{-1}F_t)(b'_0). These coefficient rows are independent when both occur, since n≥3 and every c_t nonzero while the second row is only t=1. The state blocks S^{-1}F_t (i.e. S^{-1}S^{t−1}K_0) are pairwise disjoint. Choose b'_0 to assign an unused coordinate detector to the second output, and another if needed to the first output by solving these linear equations. The second is nonzero on S^{-1}K_0, inside K, so b'_0∉L_0. An invertible M_0 preserving L_0 with M_0 b'_0=b_0 exists; choose it now and fix the required R_1 above. This is compatible with all other independently chosen suffix maps R_z. Finally set T_z^*=R_z R_{z+1}^{-1} for z≥1, T_0=M_0|L_0.

The count of owner constraints is exactly n−1 A-arm plus w W-neighbor outputs =n+C=r. All have been assigned distinct basis coordinate detectors of U_0, so U_0=0. The recurrence gives f_0=0, and full-edge elimination gives every f_z=0. Thus the projected old owner plus packet fills the whole quotient at these transport matrices. The nonzero rank-minor open intersects the dense loci of invertible simple-eigenvalue transport operators on their fixed spaces, and taking their eigenbasis columns realizes true pure W fibers E_z+λ e_z exactly as in the original proof. Consequently the full rank is actual, not merely an arbitrary transport matrix.

This removes both original auxiliary width gates; all original count and sufficiently-large-m conditions remain. The pure adjacent-critical transfer in the earlier source follows for any n≥max(3,C) with the arithmetic gcd(p,M)|C (or choose n parity to guarantee it). It does not yet address more than one coordinate deletion, broader P, or all AOP. No Lean or novelty-priority claim.
