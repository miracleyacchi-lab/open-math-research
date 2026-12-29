# Uniform two-extra lower ternary-axis leading rank: exactly one rotation deficit

Status: proved directional-rank reduction (secondary audit requested), not a full lower theorem. This concerns the actual leading tangent map of a genuine common-site specialization. The three remaining rank units (two radial directions and one rotation repair) still need a proof, not independent arbitrary higher jets.

## 1. Setting

Let the chosen axis dimension be c=3, Y the other Segre, L=dim Y, M=affine ambient dimension, h=max other factor dimensions minus one, e2=order≤2 osculating dimension. Include γ≥0 common directional pure fibers along the chosen axis. Choose t≥e2 with M≥(L+2)^4, set
q=M−γ−t(L+3)−2, r=q+2, k=L−r,
and assume 3q≥2L (lower two-extra room), 1≤k, h≤min(L/4,k).
These assumptions imply r<L and 3r≥2L+6. We prove an actual tangent rank at least the nominal lower s=3t+2 rank minus three, with the unique leading rotation kernel described below.

As in the earlier genuine grouped Grassmann proof, take true t-tuples U_i of Y points in the three basis slices and γ common points P. A_i=S_{U_i}+span(other two tuples)+S_P have exact dimension γ+t(L+3)=M−r. At u∈U_1, the first quadratic plane Q of A_1^⊥ is general in the allowable mixed Hessians: stationarity and generic simple lines give the E2(u)/T_u injection modulo S_{U_1}+S_P (slack 2t+r−e2+L+1≥0), and varying 2t other simple marks has onto Grassmann span derivative since t+1 tangents plus γ+2t−1 simple lines fill V (A_1+T_v=V, as r≤L). The true first jets B_2,B_3:W=C^L→C^r are each surjective by the symmetric dimension argument A_i+T_u=V. We do not claim their combined rank is surjective. These are simultaneous nonempty opens on genuine actual point data.

## 2. Uniform quadratic bounds

For a general r-tuple Q of mixed quadratic forms on W, its zero affine fiber has dim≤k=L−r: outside the fixed block base, r evaluation conditions cut the expected incidence dimension, and the base has dimension h≤k. All affine fibers have dimension≤k by the projective closure at infinity. These are the same homogeneous-fiber arguments as in the one-shared theorem.

Additionally rank dQ_x≥2k for EVERY x≠0. Indeed write e(x)=rank dF_x of the full mixed monomial map. It is L at support≥3, L−1 at support2, L−n_i at support1. For fixed x, varying Q makes its r rows arbitrary on this e(x)-dimensional image. Rank≤2k−1 has codimension
(r−2k+1)(e(x)−2k+1).
The first factor is 3r−2L+1≥7. For support≥2 the second is ≥2r−L≥L/3+4, so product>L−1, the dimension of that projective stratum. For support1 it is ≥2r−L−h+1≥L/12+5, whose product with ≥7 is >h−1. All e(x)>2k−1, r>2k−1. Thus each bad incidence has strictly too small dimension, and the uniform rank condition holds on a nonempty generic open of Q's. This is compatible with the actual Q plane genericity in §1, without needing any B/Q joint independence.

## 3. Uniform no-polar-combination lemma for arbitrary two fixed kernels

Let K_2=ker B_2, K_3=ker B_3, each a fixed k-plane, arbitrary correlations permitted. For generic v,w∈W the only solution of
P_Q(v,k_2)+P_Q(w,k_3)+a P_Q(v,w)+b Q(v)+c Q(w)=0,
k_2∈K_2,k_3∈K_3, a,b,c∈C, is all zero. Here P_Q is the symmetric polar vector dQ_v(w).

Proof: projectivize the nonzero parameter tuple (k_2,k_3,a,b,c), parameter dimension 2k+2. If (a,b,c) is nonzero, the homogeneous quadratic part in (v,w) has scalar symmetric coefficient matrix [[b,a],[a,c]], of rank at least one. A GL2 scalar change of variables diagonalizes this matrix over C and puts a nonzero squared term in the first variable, transforming the linear polar terms as well. Complete the square in the first variable using the fixed transformed polar coefficient. For any fixed second variable, the equation on the first is now Q(shifted variable)=a prescribed value (nonzero constant coefficient divided out). All such affine fibers have dimension≤k by §2, so the solution set in (v,w) has dimension≤L+k for this fixed tuple. The full incidence has dimension≤L+3k+2<2L, because 3q≥2L implies 3k≤L−6. If a=b=c=0 and one of k_2,k_3 is nonzero, the equation is linear in (v,w) with rank at least 2k by §2; the projective tuple then has dimension 2k−1, so incidence dimension≤2L−1. Both incidence projections miss generic pairs v,w. This argument is uniform for arbitrary fixed K_2,K_3, not an assumed transversality of the corresponding planes.

## 4. Actual two-shared leading direction rank

Choose two additional points (e_1+e_2,p(ε,v)) and (e_1+e_3,p(ε,w)), where the two pure Y paths approach the same actual u in normalized factor charts. At nonzero ε the axis variations of the two points independently add their two pure projected lines to every slice, even in a slice where the corresponding axis coefficient itself is zero. Rescale slice-1 evaluations by ε², slice-2 and slice-3 by ε; the limiting value pairs are respectively Q(v),Q(w), B_2(v),B_2(w), B_3(v),B_3(w). For generic v,w each pair is independent (the linear pairs by surjectivity, the Q pair by §3). Therefore these added radial value lines have the actual full slice dimension and their normalized quotients are defined in nearby charts.

In the leading directional tangent map we mod out by those two value lines in each slice. Each point has L−1 projective direction coordinates, modulo its own radial scaling. A zero direction (δv mod Cv,δw mod Cw) must satisfy in slice2 B_2 δv∈span(B_2(v),B_2(w)), hence δv=k_2+a w mod Cv, and in slice3 δw=k_3+b v mod Cw. These expressions are unique given the independent linear value pairs. The slice1 zero condition is
P_Q(v,k_2)+P_Q(w,k_3)+(a+b) P_Q(v,w) ∈ span(Q(v),Q(w)).
By §3 this forces k_2=k_3=0 and a+b=0. Thus the unique one-dimensional leading kernel is the genuine skew rotation (δv,δw)=(w,−v) modulo radial lines. The leading directional rank is exactly 2(L−1)−1=2L−3. This uses actual independent axis variations and genuinely normalized derivative columns; no replacement of two point inputs by arbitrary affine tangent tensors.

By nonvanishing of a leading minor, for actual sufficiently small nonzero ε the full tangent span including γ common-direction fibers and the 3t grouped marks and 2 shared points has rank at least
3(γ+t(L+3)) + 6 + (2L−3) = 3γ + (3t+2)(L+3) −3.
Thus the possible defect at this lower critical rank is at most 3 (not a proof it is zero). The missing directions are the two actual radial columns and this one skew rotation. To complete the uniform theorem, their genuine higher-order derivatives must be shown independent modulo the other leading columns. Cubic coefficients of the first block and quadratic coefficients of the linear blocks can enter these three repairs. Joint genericity of these higher jet planes across different slices is not established by the marginal Grassmann argument; assigning them independently would be invalid. This is the exact remaining reduced geometry.

## 5. Full lower theorem under a genuine generic congruence gate

The defect≤3 conclusion is already sufficient for all ranks when the lower rank has primitive SL-center divisibility G≥4. For pure γ=0, put s=3t+2 and D_c=L+3, N=3M, R=N−sD_c=3q−2L≥0; assume this is the lower critical rank, so R<D_c. The audited generic pure SL-center theorem gives G=lcm_i gcd(s,d_i) dividing the generic corank; G also divides the room R separately. Hence G divides the nonnegative generic independence defect e. Since the attained rank bound in §4 gives e≤3, G≥4 forces e=0. At the upper rank 3(t+1) the grouped t+1 independent Y tangents and 2(t+1) generic pure lines in each basis slice fill, because (t+1)D_c>M. Thus all ranks follow. This arithmetic argument uses generic pure congruence only for γ=0; it does not assume a mixed-state congruence that has not been proved.

An explicit infinite no-binary family satisfying this gate has c=3 and p≥5 an odd prime. Set D_c=(3^(2p)+1)/2, L=D_c−3, K=L/2=(3^(2p)−5)/4≡1 mod4p as above. Let Y have one vector dimension 4, one dimension 14, b=2p−3 vector dimensions 9 and a=K−8−4b vector dimensions 3. Add another vector dimension 3 for X. The projective sum is exactly 3+13+8b+2a=2K=L. Its ambient product M=56·3^E has E=a+2b=K−4p−2≡−1 mod4p, so 3M≡56 mod D_c because 3^(2p)≡−1 mod D_c. Since D_c≡2 mod3 and D_c>56, the positive remainder is r0=(2D_c+56)/3, strictly between 2D_c/3 and D_c. Thus the lower critical rank is s=3t+2, q=r0−2=(2L+56)/3, room R=56, k=L−q−2=(L−62)/3. The size assumptions are immediate (E≥8p, D_c<3^(2p), so M≥(L+2)^4 and t≥e2 as before; h=13≤min(L/4,k)). Also D_c≡1 mod4, M≡0 mod4, r0≡2 mod4, whence t=(M−r0)/D_c≡2 mod4 and s≡0 mod4. Therefore G≥4 via the dimension-4 factor. The entire family is covered by the leading-rank proof combined with the pure congruence, with no need to solve the three higher-order derivative columns. No claim that its eligible split status is negative (indeed gcd may permit a split) or of literature novelty is made.
