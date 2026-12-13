# All 22 ordinary satellite cross profiles by explicit low-dimensional constructions

## Scope and status

Replace the 22 ordinary cross templates in the retained 62-template normalized triple-overmark proof by explicit mathematics. The remaining 40 jet templates, their shared polynomial gluing, and the exact official square H2 still require their own verification. This is a simplification of existing mathematical results, not a new claimed Friedland conjecture solution. No existing Lean file is deleted or overwritten.

Sources: e3bdfa593c8842281fab3b4faf954d288c75e757; Friedland/Research/2026-12-08/uniform-satellite-overmark/PROOF.md and certify.py (blob 2da4a9dbb647daa587ffff2d8624bb25261f9e9e); ResearchVerification/Friedland/SquareH2/SatelliteCrossProfiles.lean (blob 4116572c0ff0cea8f79dea947cde515e5f0a8dc9); SatelliteRawIntegration.lean (blob 3be2dc0aa181aaaab30a022888bf33ac50eadaa3); ../universal-two-head-cross/PROOF.md.

The independent local Python/NumPy replay of the actual literal tangent and evaluation rows passed all 22 profiles and all 94 nonempty evaluation prefixes over F_1009. The analytic constructions below work over C. No Lean or official checker has been executed for the new proof. A compact reference replay is included; it does not use the old random coefficients, dense factor certificates or PLU data.

## 1. Definition of the exact cross condition

Let A=C^3, B=C^b, C'=C^c. Row marks (x_t,y_t) impose F(x_t,y_t,-)=0; column marks (x'_u,z_u) impose F(x'_u,-,z_u)=0 for a conormal tensor F. An external pair (y,z) adds three equations F(-,y,z)=0. The original profile with r row marks and s column marks has expected corank D=3bc-rc-sb. All 22 ordinary profiles satisfy D=3E for an integer E. We prove the base conormal dimension is exactly D and E actual external pairs kill it. Then every prefix of those E pairs has rank exactly 3 times its length modulo the base equations: otherwise the full rank gain would be less than 3E. No separate prefix certificates are needed. The existing finite nonzero-minor product argument glues these local specializations on the common true factor space, even though different tiles choose different witnesses. In particular the row/column factors belong to precisely the required support class (singleton, pair, or general).

Use notation S_h for h singleton coordinate marks in a width h row or column block; P_j for j disjoint width-two satellite blocks with three marks each; U_e for an unmarked width e block; G_6 for eight arbitrary marks on width six. All coordinate vectors below use the displayed private block basis. A conormal matrix can be regarded as a list of three scalar matrices or as A^*-valued entries. Identify vectors and covectors via the standard coordinate pairing; cross products are ordinary algebraic cross products, not Hermitian.

## 2. P_1 x P_1 and P_j x U_e: ten templates

Choose satellite row marks x_i=e_i, y_i=(1,s_i), s_i=0,1,2. For each long column, the row condition forces its first-coordinate i component to be a scalar multiple of the covector ell_i=(-s_i,1) on the satellite. Thus a satellite's residual quotient has three independent coordinates per column. Evaluation at y*=(0,1) reads those coordinates without loss. For P_j x U_e take one probe (y*,e_l) per satellite per unmarked column. It kills all 3je residual dimensions, at exactly je probes, for arbitrary j,e. This gives profiles 12--20.

For P_1 x P_1 use column marks x'_i=e_i+e_(i+1), z'_i=(1,s_i) cyclically. After the row conditions, the i-th 2x2 slice has form ell_i^T (p_i,q_i). The column conditions give (p_i+s_i q_i)ell_i+(p_(i+1)+s_i q_(i+1))ell_(i+1)=0. Adjacent ell's independent imply p_i+s_i q_i=p_i+s_(i-1)q_i=0. Thus all p_i,q_i vanish. This is the previous universal two-head cross lemma at a=3. The base is full with 12 independent equations; E=0 (profile 0).

## 3. P_j x S_3: three templates

Use the same satellite row marks. Let the singleton column first vectors be v_l=(l^2,l,1), l=1,2,3, and column long vectors the coordinate units. For column l, write the satellite conormal as the three row covectors c_i ell_i. The additional singleton constraint is sum_i (v_l)_i c_i ell_i=0, a rank-two system because all (v_l)_i nonzero and the ell_i span a two-dimensional space. Since ell_0-2ell_1+ell_2=0, its solutions are c_i=lambda_l alpha_i/(v_l)_i, alpha=(1,-2,1). Evaluating y*=(0,1) and z=(1,1,1) gives the three equations with coefficient matrix diag(alpha_i)*(1/(v_l)_i)_(i,l). Multiplying column l by l^2 converts the latter to the Vandermonde column (1,l,l^2). It is invertible. Thus the one probe kills all three remaining scalar variables for each satellite; use one per satellite. Base conormal dimension 3j, probes j; profiles 1--3. This works for arbitrary j with the same three singleton column marks.

## 4. S_h x S_3: a first-order general theorem

Works for every h>=2, in particular profiles 4--6 (h=3,4,5). Choose row first vectors x_i=(1,s_i,s_i^2), where s_i=i+1 for i=0,...,h-1; column first vectors e_j, j=0,1,2. Row and column long factors are the matching coordinate units. Each cross cell is a scalar multiple u_ij L_ij of L_ij=x_i cross e_j. Every L_ij is nonzero, and the base conormal has dimension 3h. For a given row i the three L_ij span x_i^perp. Define z_i=(1,s_i^2,s_i^4), which has no zero entries. Let T_i(z) map u=(u_0,u_1,u_2) to sum_j z_j u_j L_ij. Then T_i(z_i) has rank two, with kernel generated by k_i=((x_i)_j/(z_i)_j)_j; its image is x_i^perp.

Use h external probes with row vector e_i+delta*e_(i+1) (cyclic next row), column vector z_i. Their joint map is M(delta)=M0+delta*M1, where M0 is the direct sum of the T_i(z_i). Its kernel and cokernel each have dimension h. Identify the cokernel in row i by contraction with x_i. The induced first-order map from ker M0 to coker M0 is a cyclic permutation times nonzero scalars
x_i dot T_(i+1)(z_i) k_(i+1)
= det[x_i,x_(i+1), (1,s_i^2/s_(i+1),(s_i^2/s_(i+1))^2)].
The three parameters s_i, s_(i+1), s_i^2/s_(i+1) are pairwise distinct: both s positive and unequal, so equality with either would imply s_i=s_(i+1). The Vandermonde determinant is nonzero. This includes the wraparound neighbor. Therefore the induced first-order map is invertible.

Elementary degeneration justification: choose domain basis consisting of a complement of ker M0 followed by its basis, and codomain basis of im M0 followed by a complement. The upper-left block of M0 is invertible and its other blocks are zero. Divide the last h columns of M(delta) by delta for delta!=0. The resulting polynomial matrix at delta=0 is upper block triangular, with invertible upper-left block and the above invertible induced map on the lower-right block. Its determinant is nonzero at zero; hence a nonzero delta makes the original M(delta) invertible. This does not assume independence of arbitrary relative subspaces. The exact replay happens to pass with delta=1 for all three needed h, but the general proof does not rely on that numerical observation.

## 5. S_h x U_e: five templates

Here each row's column vectors lie in the plane x_i^perp and the base conormal dimension is 2he. The five cases are (h,e)=(3,1),(3,2),(3,3),(4,3),(5,3).

h=3, any e: x_i=e_i. On each unmarked column use two probes with y=(1,1,1),(1,2,3). Each first coordinate has two unknown row entries (the entry at its own row is zero), and the resulting 2x2 system is invertible by distinct coefficients. Exactly 2e probes suffice.

h=4,e=3: x_1=e_1,x_2=e_2,x_3=e_3,x_4=(1,1,1). For column 1 use y=e_1+e_2 and e_3+e_4; for column 2 use e_1+e_3 and e_2+e_4; for column 3 use e_1+e_4 and e_2+e_3. These six probes reduce each matched pair to one scalar, with F_i=lambda*(x_i cross x_j), F_j=-F_i. Denote the six scalars by A,B,C,D,E,F in pair order (12,34),(13,24),(14,23). Now take probes
y=(2,1,1,2), z=(1,2,0),
y=(1,1,2,0), z=(1,1,2).
Their six equations are
B-2D=0, -B-2C=0, A+2D=0,
-2B+D-2F=0, 2B+C-2E=0, -D+2E=0.
The first, second, and last give B=2D,C=-D,E=D/2; the fifth gives 2D=0. Then every scalar is zero. This is direct scalar elimination, not a large matrix certificate. Eight probes kill the 24-dimensional quotient.

h=5,e=3: x_1=e_1,x_2=e_2,x_3=e_3,x_4=(1,1,1),x_5=(1,2,3). In column 1 retain pair (1,2); column 2 retain pair (1,3); column 3 retain pair (2,3). For each column take one probe summing its pair, and two probes on the complementary triple with coefficient vectors (1,1,1),(1,2,3) in increasing row order. Each complementary triple consists of x_4,x_5 and one coordinate unit; these are independent (the relevant 2x2 minors are nonzero). The two triple probes force its three vector unknowns to be scalar multiples of a common vector in the intersection of three annihilator planes, hence zero. The pair leaves one scalar along x_i cross x_j. Nine probes now leave three scalars on three independent coordinate lines. One last probe with y=(1,2,3,0,0), z=(1,1,1) gives nonzero multiples of these three lines, killing them. Exactly 10 probes suffice for 30 dimensions. No finite rank certificate remains.

## 6. G_6 x U_3: Cauchy interpolation, profile 21

The eight general row marks may be specialized to two singleton marks with first vectors x_1=(1,-1,0), x_2=(0,1,-1), on rows 1,2, and two width-two satellites on rows (3,4),(5,6), each with the three coordinate first vectors and slopes 0,1,2. The row-mark vectors are independent: the two singleton supports are separate and the three marked first vectors in each satellite are independent. Thus the base conormal has dimension (18-8)*3=30.

The second satellite is killed by three probes as in P_1 x U_3. For the two singleton rows and first satellite write the remaining first-coordinate vectors for column l as F_1l,F_2l and the satellite residual vector S_l in C^3. For l=1,2,3 set t_l=3,4,5 respectively. First take probe with y=e_1+e_3+t_l e_4 and z=e_l. It gives F_1l+D_l S_l=0, where D_l=diag(t_l-s_i) for s_i=0,1,2. Next take y=e_1+e_2, z=e_l, giving F_2l=-F_1l. The two singleton annihilator planes intersect in L=C*(1,1,1), so F_1l=lambda_l*(1,1,1), S_l=-lambda_l D_l^-1*(1,1,1). A final probe y=e_4,z=(1,1,1) gives sum_l lambda_l/(t_l-s_i)=0 for each i. The Cauchy matrix (1/(t_l-s_i)) is invertible: multiply the rational function sum_l lambda_l/(t_l-X) by prod_l(t_l-X); the resulting polynomial of degree <=2 vanishes at three distinct s_i, hence is zero. Evaluate at t_l to get lambda_l=0. All remaining conormal coordinates vanish. The first part takes seven probes, the second satellite three, totaling exactly ten. This proves the general anchor cross rank on its unrestricted eight-mark parameter domain; it does NOT require the separate general anchor jet witness to have this special block structure.

## 7. Exact scope of the reduction and Lean route

The above covers the profile indices 0--21 of SatelliteCrossProfiles, in that order. With the exact base dimensions and full external gain, all prefix ranks follow by the elementary dimension argument in Section 1. Therefore the 22 ordinary cross PLU/dense certificates can be replaced by the shared symbolic proofs, once formalized. The G6 specialization is only used for the ordinary cross against U3; its full diagonal tangent or jet behavior is not asserted. The 40 jet templates are untouched. Source candidate OrdinaryCrossKernel.lean proves some elementary kernel identities used here; it is outside the active root and uncompiled. The Lean geometric interfaces, actual factor instantiation and all-prefix transfer still need checking before replacing the old library.

Local replay: 22/22 exact profiles, 94/94 nonempty prefixes, S_h x S3 delta=1 for h=3,4,5. Prime 1009, integer modular Gaussian elimination; executed successfully in the working container, no Lean check. The verified replay in the container is the source of the numerical report; the included reproducer uses the same explicit factors and equivalent row elimination. No change to official repository, no official submission, no claim that the remaining 40 finite templates are already unnecessary.
