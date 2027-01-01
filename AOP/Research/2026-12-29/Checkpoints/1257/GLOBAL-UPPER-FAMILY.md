# Actual global upper critical rank family through one-donor two-recipient packets

2027-01-01. First explicit unconditional global upper result from BINNED-MANY-UPPER.md and MOVABLE-SINGLETON.md (with donor/receiver vertical and rectangular supplement). No claim lower critical rank or all ranks until lower proved. All integer checks symbolic, no tensor computations.

For any integer l≥4 with l≡1 mod3, actual physical widths
   A=B=m=4l+2, C=10l+8, D=6l−1.
Third split L=C/2=5l+4, t=(4l+2)*2l, row/column degree k=2l even, V=4l−1 odd, g=D−V=2l, S=24l+8, W=S−C=14l. Factors all ≥18. The sorted tuple is (m,m,D,C) up to permutation; aspect ratio C/m<3, no implication beyond this explicit family.

True upper critical rank R=ceil(ABCD/S)=Lt−z. Identity tS−2m²D=4m gives z=floor(L*4m/S). Since L divisible3, and
    4m/S = 2/3 + 2/(18l+6),
    0 < L*2/(18l+6) < 1 (l≥4),
we have z=2L/3. Thus use exactly L/3 high third slabs with t owners, each paired in disjoint packet with two of 2L/3 low slabs with t−1 owners. Recipient/donor surplus:
   κ=4m−2z=(28l+8)/3,
   δ=W−κ=(14l−8)/3,
   κ−2δ=8≥0.
P=2, κ^0=2δ, δ even (l=3q+1 ⇒ δ=14q+2), g even, δ≥g. Required total assigned normal active bins over all cols b=P(δ−g)/2=δ−g=(8l−8)/3. Each of two receivers gets (δ−g)/2 bins. Allocate these across special columns arbitrarily subject to owner disjointness below.

## Genuine regular coordinate grids and active owner disjoint allocation

On m×m physical coordinate cells, donor regular grid G_D uses cyclic shifts 0..k−1, planned recipient regular grid G_Q^+ uses shifts k..2k−1; disjoint, each row/col degree k and t=m k. Delete recipient edge p=(row0,column k). For each of g=k special cols choose distinct A-row a_s=0,1,...,k−1 for its distinguished donor active bin size4. Each row has k≥8 donor owners, so possible. For a_s>0, planned recipient row a_s and deleted recipient row0 share physical column 2k−1 (since row shifting by a_s keeps that column in interval [a_s+k,a_s+2k−1]; and 2k−1 lies in deleted row remaining cells, different from k). No wrap since a_s≤k−1 and for this point explicit interval check. Therefore MOVABLE-SINGLETON applies independently at each special col, singleton moved to a_s by crossing two recipient owner cells of common column. All distinguished donor bins in distinct rows, physical owners disjoint.

Choose all b additional active donor bins of size4 disjoint using rows k..m−1, none in distinguished rows. Each row capacity floor(k/4)=floor(l/2), total (2l+2)floor(l/2)≥(8l−8)/3 for l≥4 (e.g. floor(l/2)≥(l−1)/2 gives capacity≥l²−1≥(8l−8)/3). Choose them and assign half to each receiver, arbitrary specified special col for each bin; disjoint physical owners across EVERY active bin and column by construction. Nonactive owner pairings within each row possible because all active bin sizes4 and row degree even. Singleton moves create only rook-connected actual pure kernel groups as proven. Receiver physical marks unrestricted common chart, one receiver witness at a time.

## Exterior budget

Per packet F≤g m² fixed special radial labels. E_D=g+2b, E_j≤b. With R=Lt−2L/3 and g=2l,
  R−3t+2−g m²−(g+2b)
    = 8l³−4l²−(44/3)l+14/3 > 0 for l≥4,
by expansion. (R−3t+2 counts labels outside the donor+two recipients.) Thus strong exterior budget of BINNED-MANY-UPPER holds. R≤ABD since C<S. All remaining gates V odd, A+B even, κ0≤κ verified above.

## Actual global rank

For each of the L/3 disjoint packets, actual rank proof of BINNED-MANY-UPPER yields full combined ambient of its three literal third slabs, in quotient by common S (and full common radial contribution there); other packets' marks merely exterior free actual pure labels in that proof, no restriction on their core parameters in the resulting unconditional nonempty rank-open existence statement. All proofs refer to SAME R and actual owner population roster. For each packet, actual finite third-vector tilt confined to its own three slabs, preserving no component outside packet and fixing all core labels. Its full packet minor nonempty on the unrestricted physical parameter space with each ordinary third vector lying in its own assigned packet (rather than individual slab after tilt). The packet proof uses outside owners only through common S, independent of their third vectors. Thus extend each nonempty open to common unrestricted product of all actual core marks and all packet-supported third vectors. Intersection of finitely many such nonempty polynomial rank opens in irreducible product nonempty. At common point, actual full tangent span is direct sum of all packet ambient spaces (radial space is U_total⊗S, ordinary within-core tangent arms packet-supported); each full. Hence true affine secant tangent rank full at R=ceil(ABCD/S), and for every larger rank by appending points. 

No formal Lean or global AOP proof. Lower critical rank for this family still requires different transfer (at R−1 donor surplus exceeds capacity of two recipients by 2 and additional recipient sharing needed), so only the upper and larger ranks are claimed. This is actual global new rank coverage, not local pair/packet nonvacuity.
