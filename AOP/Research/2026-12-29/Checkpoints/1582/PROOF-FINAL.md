# Actual one-missing-crop ruling graph and all `(3,N,N,N+1)` for N>=162

2027-01-02 JST. Exact independent mathematical addendum to ruling graph source SHA2fcb244bb526ad7bc2d0f63b88b9093b27cc95a7b0976adec1329664ffbcb64f (accepted CP1570), and eight-residue consumer SHA316efc841d4ec1b6e93114cd1d51b2b363d1cf174a7a5ec294545b7fac0c13a8. No inherited strict PAPER upper, no numerical tensor computations, no assumption of nondefectivity at the cropped upper critical. Parent and independent peer admission needed. This is a new smaller-threshold physical proof; very large fixed-offset formats already covered by earlier CP1479.

## 1. Actual one-missing-crop witness

Use the exact notation of the accepted one-dimensional crop ruling graph. Core V is the actual tensor product of at least three physical factors, with ambient dimension P, affine tangent width F=G+1. At a receiver, m ordinary labels and m+s actual exterior donor radial labels span the center L of true generic dimension

    m F + m+s

by the original actual core LOWER at m and radial append. For a selected physical factor i of dimension d_i write the core as V_i tensor W, with W the actual product of the OTHER factors, ambient P/d_i and affine tangent width R_i+1, R_i=G-(d_i-1). Fix the designated receiver point p=p_i tensor p_W, one of the m receiver owners and among the first m−1 of them. In particular m>=2. It is NOT an exterior label. For a fixed complementary direction u in V_i/p_i choose a lift and a hyperplane V_i0 containing p_i and complementary to the line C u. In W let T_p^comp be the chosen projective tangent complement of the radial p_W in its affine tangent T_pW. The E block in CP1570 is

    E_u = C u tensor T_p^comp,      dim E_u=R_i.

Assume:
- actual cropped (d_i−1, other dims) ordinary LOWER at m−1, i.e. the actual m−1 generic cropped tangents have independent columns of total dimension (m−1)(F−1);
- m>=2, factor dimensions other than i >=2, and

      m−1+(R_i+1)+R_i <= P/d_i,       (1)
      mF+m+s+R_i <= P.                (2)

Then the actual projected E_u in V/L loses at most

    lambda_i = (d_i−1)+2     if W has exactly two actual factors;
               (d_i−1)       if W has at least three actual factors.

Proof: specialize just the first m−1 actual receiver labels into V_i0 tensor W; their full uncropped tangent span splits as true cropped ordinary tangent span of rank (m−1)(F−1) and the u slot containing m−1 independent genuine pure W products. Require these products independent after quotient by T_qW+T_p^comp for an auxiliary pure point q of W. Choose q_W to be a pure product of nonzero vectors in the selected physical complements of every factor of p_W. Complete each p factor and chosen q factor to a basis of that actual factor using the same complement, so every p_W tangent basis vector other than p_W lies in T_p^comp, and p_W does not lie in T_qW+T_p^comp (coordinate Hamming support). This choice is an allowed fixed witness, not a claim q must generically stay in complements. The fixed designated radial p_W, among the m−1, thus projects nonzero. The indicated quotient is spanned by projected actual pure W products, so by (1) there is a nonempty rank-open for the other m−2 freely generic old W labels after reserving this designated radial. Its pullback to the full irreducible cropped-owner label space with p fixed intersects the actual cropped ordinary independence rank-open, which is nonempty with p fixed by physical product GL inside that crop. Neither quotient independence nor cropped rank is presumed for a restricted arbitrary normal; these are two nonempty opens of the same genuine mark chart.

Choose the m-th actual receiver point to be u tensor q_W. Its W-arm gives all of C u tensor T_qW, dimension R_i+1. Ignore its other d_i−1 independent V_i-direction tangent columns (they may still exist and only help). They need not have rank after quotient. By the chosen bases, T_pW and T_qW are coordinate spans of their respective Hamming-radius-one balls. For exactly two factors their intersection has dimension two (the two crossed cells); for at least three factors the two balls are disjoint since the centers differ in each coordinate. Consequently dim(T_qW cap T_p^comp)<=ell, where ell=2 or 0 respectively, for the stipulated physical tangent complement (indeed the intersection bound holds for any complement). By (1) and the preceding common rank-open the old radial products are disjoint from T_qW+T_p^comp. Thus the sum of the first m−1 full receiver tangents, the W-arm at the extra actual receiver point, and E_u has actual rank at least

    (m−1)F+(R_i+1)+R_i−ell
       = mF+R_i−[(d_i−1)+ell].

This is an actual subspace of the full receiver tangent sum plus E_u; nothing about independent rank of the m actual points in the cropped format has been assumed.

Now add all m+s actual donor radial labels generically: projected pure core products span the quotient by the full special receiver tangent sum+E_u, whose dimension is at most mF+R_i, so (2) supplies m+s independent actual labels. At this witness,

    rank(L_special+E_u) >= mF+m+s+R_i−lambda_i.

Release all actual receiver and donor labels to their full original irreducible generic parameter space; the rank lower bound is an ordinary polynomial minor open, while dim L=mF+m+s is the original actual generic full rank open. Intersect these opens. Hence

    rank(pi_L E_u) >= R_i−lambda_i.

The specialization itself need not have full rank L, and no special kernel/coker is transported as an exact object. Only this lower rank minor is released. The test point p can first be fixed by physical GL; varying actual p,u gives the same nonempty rank-open on their pair of chart variables, exactly as in CP1570. For the common moving ruling graph, choose generic h test forms on V/L with h<R_i−lambda_i. Their restriction to this image has full rank h on the same rank chart (restriction of all quotient linear forms to a subspace is onto). For generic u, pick a nonzero projected coefficient pi_L(u tensor v) in the test kernel, lift to actual v in T_p^comp. The genuine CP1570 ruling arc has this coefficient, not a formal independent normal. It supplies the original graph's whole physical i-th ruling, hence spans the i-th factor tangent by the generic u directions. Repeat finitely many true i/receiver choices by common nonempty label/form opens, exactly as in CP1570. All original outer graph, donor kernel, test-rank incidence and sign guards retained.

This proves a new sufficient ruling projection gate, not a general rank formula: with actual cropped LOWER at m−1 and (1),(2), the old h<R_i may be replaced by h<R_i−lambda_i. Different factors may use the independent-m crop of CP1570 or the present m−1 crop, in the same receiver proof. No claim when m−1 actual cropped independence fails.

## 2. Previously missing residue N=9J+8

Let N>=162, N=9J+8, hence J>=18. Actual (3,N,N,N+1), use the width-3 output splitting the genuine core (N,N,N+1). Put

    P=N^2(N+1), G=3N−2, F=G+1, S=G+3,
    m=27J^2+50J+23.

As in the exact prior table:
- lower critical r0=3m, e0=P−r0−mG=J+1;
- upper critical r1=3m+1, e1=P−r1−mG=J;
- strict nonperfect (0<e1<G), one true donor at m+1 ordinary and two receivers at m.
These follow by exact polynomial multiplication (not rank evaluations). The original actual core has genuine independent ordinary points at m+2: the exact old CP0284 LOWER provider (SHORT161 SHA6881322c41d4ace50f45a8f8b9fb7ca0fc1e64318b3de494210b3c4c85983697, final audit SHAe57192ac998d672f70e519b1ac4544c6783a78b565c214c3189c238ab145cb4a at Git7239926c0fc68b49a6cee424e31526f08dbd4a53) applies since N>=162 and N+1<=17N, genuine short strict. The original raw cutoff exceeds P/S by 2P/(FS)>N/5>2. Only this true historical LOWER is used.

The lower endpoint r0 has all three slots m ordinary, full raw independence with actual shared radials, already the direct case of prior proof. For upper r1, s=1, true kernel donor size G−e1 and receiver deficiency e1: use h=e1=J (no shaved upper). The exact preceding scalar mixed guard and all CP1304 capacities apply also to v8, since their proof used only N>=162 and 0<e_i<G, with one donor at m+1 (s=1) allowed because e1<=G/2. Explicitly N_free=r1−(2m+1)=m, m>=2G, N_free>=ceil(3G/2)>=G−J, m>=G−J, N_free+e1>=F, R_i<=N_free+e1, and m+R_i<=N^2. Original center residual is N_free+e1=P−mF−(m+1), so (2) follows from R_i<=N_free+e1.

For the larger physical dimension N+1, crop by one gives (N,N,N) actual LOWER at m: mG−N^3=(2J+2)−N<0, and its largest-square lower is in the same audited exact CP0284 SHORT161 provider. Standard CP1570 ruling condition h=J<R_i=2N−2 holds.

For either N-dimensional factor, crop by one gives actual (N−1,N,N+1), strict short and min>=161. Its raw cropped excess at m is exactly

    mG−N(N−1)(N+1)=2J+2,

which is positive but less than G. Thus (m−1)G is BELOW this actual cropped raw critical; true m−1 independence by the same actual audited SHORT161 lower (never use upper saturation there). The new one-missing-crop gate applies: here R_i=2N−1, d_i=N, ell=2, lambda_i=N+1, so actual projected E_u rank>=N−2. This exceeds h=J since N−2=9J+6.
For (1), the other-factor product has dimension N(N+1), and

    m−1+(R_i+1)+R_i = m+4N−2 <= N(N+1)/3+4N−2 < N(N+1)

for N>=162, using m<=N(N+1)/3. All factor dimensions >=2. Thus the two formerly missing physical factor directions each have true directed ruling graph coverage. Combined with the third factor from CP1570, the common actual graph spans the required physical tangent and reaches the original CP1304 full upper. Actual lower and upper critical ranks both attained; all ordinary ranks follow by subsets and appending. No uncropped or cropped upper has been borrowed from the H3 manuscript.

## 3. Exact combined scope

After independent admission of the prior eight-residue consumer (SHA316efc841d4ec1b6e93114cd1d51b2b363d1cf174a7a5ec294545b7fac0c13a8) and this addendum, every actual (3,N,N,N+1), N>=162, has expected ordinary secant dimension at EVERY rank. This is one family, not unrestricted min3 or all AOP. Other offsets, N<162, and arbitrary min3 aspects are outside this statement. No new finite raw certificates or hypothetical cropped upper are needed.
