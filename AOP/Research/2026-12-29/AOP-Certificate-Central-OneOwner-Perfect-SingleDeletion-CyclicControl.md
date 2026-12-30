# Actual central one-owner perfect mixed rank by one coordinate deletion and cyclic control

This proves a new true local mixed perfect family for every even physical core, near the balanced density M/2, including cores with no outside-coordinate capacity. It uses the actual arbitrary-H coordinate-deletion graph and a full explicit dual recurrence for the SAME external packet. The pure one-missing-cell transfer can then give adjacent nonperfect pure all-rank families (last section).

## 1. Exact mixed statement

Let W be a physical product of at least two nontrivial factors with an even physical factor, M=dim W=2q_0, w projective dimension sum, C=w−1≥1. Choose integer A width n>q_0 with gcd(n,q_0)=1. Set inclusive B-radial count
   P=q_0 n+1, H=(M−1)n−P=(q_0−1)n−1.
Use one true own point, P−1 external B fibers, and Q−1 external A fibers at B dimension m. Require the perfect arithmetic
   Pm+Qn+C=Mnm,
equivalently Q=q_0 m−(m+C)/n is a positive integer. Put r=n+C and d_0=(m+r)/n, so d_0 is integer. Assume d_0≥2r (a sufficient large-m gate; in particular 0<d_0<m). Then the actual mixed span is FULL.

All calculations below are over C. The proof constructs the actual projected owner directions, then exact full relative packet rank. It does not claim arbitrary P or arbitrary deletion counts.

## 2. One-deletion actual old graph and coordinate owner punctures

Use the full physical half graph of AOP-Certificate-OneOwner-ArbitraryLargeH-CoordinateDeletion-ActualGraph.md, with q_0 words per half, cyclically rotated old1,...,old(q_0−1),old0 so its two endpoints differ in one lower physical digit (choose the first mixed-radix digit outside the paired factor). Denote E_z,e_z for z modulo q_0. Take q_0 n true graph eigenmarks of cyclic T on half words and weighted backward cyclic D on A basis a_s, D a_s=a_{s−1} for s≥1, D a_0=γ a_{n−1}, γ>1. Their quotient is exactly the q_0 n coordinate rows E_z a_s, with e_z a_s mapping to E_{z+1} D a_s. There are no further links.

Take one additional true coordinate radial mark E_0 a_0 as designated own point, killing that single coordinate row (for all B components). Its projected residual A/W tangent is exactly a coordinate set of n+C rows, as proved in the cited graph note: A-arm E_0 a_s for s≠0, E-half W neighbors at (z,0), z≠0, and e-half W neighbors mapping to (z+1,n−1), z+1≠0. The last inequality holds because e_{q_0−1} differs from E_0 in both paired factor and one lower digit, so is not a W Hamming neighbor. All these coordinates are distinct. In particular e_0 is a true neighbor and supplies the row (1,n−1). These are the only owner-punctured rows. Let the actual owner B label be a nonzero vector b_0 to be chosen later.

After quotient of the P old radial B fibers, the further owner residual tangent means that in each of these n+C coordinate rows modulo the sole deleted row we may quotient its B space by span(b_0). To prove full mixed rank it suffices to fill all these projected rows with the external A packet. Equivalently an annihilating dual family f_(z,s)∈B^* must be zero under f_(0,0)=0 (deleted row) and f_(z,s)(b_0)=0 at every owner-punctured row.

## 3. Actual edge labels, initially general invertible transports

For each z≠0 use m external A fibers with W labels E_z+λ e_z and B labels chosen as an eigenbasis of an invertible operator T_z on B (eigenvalue λ for its eigenvector). For z=0 use m−d_0 such fibers whose B vectors form an eigenbasis of an invertible operator T_0 on an (m−d_0)-dimensional subspace L_0 of B. These are genuine pure W labels because E_z and e_z differ only in the same physical paired factor. The total number of external A fibers is
   (q_0−1)m+(m−d_0)=q_0m−d_0=Q−1,
as required.

To prove rank, first permit arbitrary invertible operators T_z on their spaces and use arbitrary fixed vector bases. Form columns that project in row (z,s) to its input basis vector v and in row (z+1,s−1 mod n) to d_s T_z v (d_s=1 if s≥1, γ if s=0). This is a polynomial linear matrix in actual operator entries on fixed spaces. When the operators have eigenbases, replacing each input basis by its eigenbasis is an invertible column operation for every A coordinate, and makes exactly the genuine pure labels described above. Therefore it is enough to exhibit full rank for arbitrary invertible operators, then intersect the resulting nonzero-minor locus with their dense open simple-eigenvalue loci. We will do so. At the final specialization all labels are actual pure. No arbitrary projected rank inference is used.

Write σ(z,s)=(z+1 mod q_0,s−1 mod n). Since gcd(q_0,n)=1, σ is ONE cyclic permutation of all q_0 n vertices. Enumerate starting from v_0=(0,0), the deleted vertex, along this cycle. Group its edges into n loops of q_0 steps, always beginning in slot z=0. Let f_t be the dual covector at the z=0 vertex of loop t (0≤t≤n), where f_0=f_n=0 at the same deleted vertex. Let f_{t,z} at slot z in loop t for 1≤z≤q_0−1. Its A coordinate is s=−t q_0−z modulo n.

At a full edge z≠0 the annihilation equations are the exact vector equality
   f_(z,s)+d_s T_z^* f_{σ(z,s)}=0.
At the deficient edge z=0 they are its restriction to L_0. Here T_z^* denotes algebraic dual, not Hermitian adjoint. Extend T_0 to an invertible operator M_0 on B preserving L_0. With K=ann(L_0)⊂B^*, the deficient equation is
   f_t + d_s M_0^* f_{t,1} ∈ K.
All scalar d_s are nonzero.

## 4. Exact cyclic control recurrence

Choose a coordinate basis of B^*, indexed 0,...,m−1. Let S be its cyclic permutation shift by d_0. Let K' be the coordinate span of indices 0,...,d_0−1, and choose K=S^{-1}K', L_0=ann(K) in B. Note m=n d_0−r with r=n+C and d_0≥2r. Thus K is the last d_0-coordinate block of B^*.

For z≥1 let R_z=T_z^* T_{z+1}^* ... T_{q_0−1}^*, and R_{q_0}=I. We will choose the full transports so
   R_1=(M_0^*)^{-1} S^{-1}.
For any choice of other invertible suffix maps R_z (2≤z≤q_0−1), this determines the full operators by T_z^*=R_z R_{z+1}^{-1}.

Traversing the full edges within loop t yields f_{t,z}=α_{t,z} R_z f_{t+1} for z≥1, with α_{t,z} a known nonzero scalar (the product of signs and D edge weights). The deficient relation becomes
   f_t+β_t S^{-1}f_{t+1}∈K
for nonzero β_t. Normalize f_t by loop scalars c_t≠0 with c_{t+1}=−β_t c_t, setting F_t=c_t f_t. Then precisely
   F_0=F_n=0,    F_{t+1}=S F_t+U_t,    U_t∈K'.
There is no restriction on U_t other than K' from this equation.

The end condition is Σ_{t=0}^{n−1} S^{n−1−t} U_t=0. The n shifted coordinate blocks S^j K' run through n d_0=m+r consecutive coordinate positions on the circle of length m. They fill all m coordinates, with exactly one overlap: the first r positions from j=0 are repeated by the tail of j=n−1; all intermediate blocks disjoint, since d_0≥2r. Thus U_t=0 for t=1,...,n−2, and U_0 lies in K_0, the last r coordinates of K'. U_{n−1} is uniquely its cancelling shifted negative. Every possible annihilator is therefore determined by U_0∈K_0, dimension r. For t=1,...,n−1 its state is
   F_t=S^{t−1} U_0.
These state subspaces are pairwise disjoint coordinate blocks of length r. Also S^{-1}K_0 is the last r coordinates of B^*, disjoint from all those state blocks because d_0≥2r. The last state block S^{n−2}K_0 is the first r coordinates of K (m−d_0,...,m−d_0+r−1), while S^{-1}K_0 is the last r coordinates of K.

## 5. Actual owner punctures kill exactly all r free control tokens

We now select b_0,M_0,R_z so the r puncture constraints on U_0 are independent coordinate detector functionals. This is possible even though b_0 is physically ONE shared vector.

At every z=0 vertex except the deleted one there is an A-arm owner puncture. These n−1 outputs are f_t(b_0)=0, equivalently F_t(b_0)=0 for t=1,...,n−1 (nonzero factors dropped). Since their state blocks S^{t−1}K_0 are pairwise disjoint, choose b_0 giving ANY specified scalar coordinate functional on U_0 independently at each of these times. Allocate n−1 different coordinate detectors among the r coordinates of U_0. The final such detector is nonzero on a coordinate of the last state block inside K, so b_0∉L_0.

The other punctures occur at slots z≥1 with A coordinate 0 (E-half neighbor) or n−1 (e-half neighbor). NONE is in the last loop t=n−1: its A coordinate at z≥1 is q_0−z (because n>q_0), which is between 1 and q_0−1<n−1. Thus whenever these punctures use F_{t+1}, it is one of the n−1 ordinary state blocks, not F_n=0.

For z=1 more care is needed because its suffix R_1 was fixed by the recurrence. Choose a second vector b'_0 outside L_0 and choose invertible M_0 preserving L_0 with M_0 b'_0=b_0. Such a map exists for any two vectors outside L_0 (choose bases extending L_0 and each vector). Its restriction will be T_0. Then the z=1 output, up to scalar, is
   (R_1 F_{t+1})(b_0)=(S^{-1}F_{t+1})(b'_0)
     =(F_t+S^{-1} U_t)(b'_0).
There is the genuine e_0 neighbor puncture at z=1 in loop t=0 (its A coordinate n−1); this reads (S^{-1}U_0)(b'_0), and we assign it one as-yet unused coordinate detector. If z=1 additionally has an E-half-neighbor puncture (A coordinate0), it occurs in an interior loop (not 0 or n−1), so reads F_t(b'_0) with U_t=0. Assign it another unused detector. These b'_0 inputs lie in disjoint blocks: S^{-1}K_0 disjoint from all ordinary state blocks. Hence the choices are compatible. The first detector is nonzero on the last r coords of K, so b'_0∉L_0 as required. This fixes M_0 and R_1 with the desired recurrence.

For every z≥2, choose freely a nonzero vector b_z to be R_z^* b_0 (here this notation denotes the transpose map on B of the already dual-space operator R_z). An invertible R_z realizing that vector exists since b_0 and b_z nonzero. Each owner puncture at this slot reads (R_z F_{t+1})(b_0)=F_{t+1}(b_z) up to nonzero scalar. Distinct punctures at fixed z occur at distinct loops, so use disjoint ordinary state blocks. Choose b_z so each such output is a distinct unused coordinate detector on U_0. If there is no puncture at a slot, choose any nonzero b_z. Different z have independent suffix choices, and full T_z are finally obtained from R_z R_{z+1}^{-1} as above, keeping the required R_1 and R_{q_0}=I. Thus no additional transport compatibility is assumed.

In total exactly n+C=r owner puncture constraints were assigned distinct coordinate detectors of U_0. They force U_0=0. The recurrence then gives all U_t, F_t and interior f_{t,z} zero. Hence the projected packet plus the actual owner tangent fills all retained rows for these arbitrary invertible transport matrices.

As explained in §3, this full-rank condition is a nonempty Zariski open on the physical-column transport matrix entries, with b_0 and L_0 fixed. Intersect with the dense opens where every T_z on its own space is invertible diagonalizable with simple spectrum (including T_0 on L_0). Choose a point in their intersection. Replace bases of their fiber columns by eigenbases. This realizes the entire resulting packet by actual pure W labels E_z+λ e_z and actual B eigenvectors; full rank survives. The graph eigenmarks, coordinate owner, B label and all actual owner directions stay fixed. Thus this is a genuine full mixed perfect witness.

## 6. Pure adjacent-critical consequence

For any fixed even physical W above choose n>q_0, n≥C and gcd(n,q_0)=1, put p=q_0 n+1, q=q_0 n−1. This local theorem supplies the exact dependency (B) of AOP-Certificate-Pure-OneMissingCell-AbstractSeedGate-DenseC1C2-Aspects.md for all sufficiently large m with q m−nQ_j=C (indeed m+C divisible n). The natural density n≤p≤(M−1)n holds; dependency (A) is the accepted full natural even projected packet. D=gcd(n,q)=1. We also need gcd(p,q) divides C, equivalently gcd(p,M) divides C. This gcd is at most two (p coprime q_0). It can ALWAYS be made one by choosing n even if q_0 is odd, still coprime q_0, or any n coprime q_0 if q_0 even (then p odd). Infinitely many such n exist (e.g. n=2(q_0 L+1) in odd case, n=q_0 L+1 in even case, large L).

Therefore the abstract pure transfer yields true adjacent critical nonperfect all-rank families
   a=n Q, b=(p a+C(p+1))/q
for all sufficiently large Q in the exact congruence there. Their asymptotic aspect ratio p/q=(q_0 n+1)/(q_0 n−1) approaches 1 from above for every even core, including cores where the earlier outside H_0=C construction could not approach balanced. This is a genuine pure consequence of the new local perfect theorem and established common shared-A-arm transfer.

No arbitrary higher deletion count, arbitrary p/n interval, odd cores, or full AOP is claimed. No numerical scan, Lean or publication-priority claim.
