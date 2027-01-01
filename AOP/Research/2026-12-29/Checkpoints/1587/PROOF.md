# Actual k-missing-crop ruling: arbitrary physical core order, rank loss computed from true Hamming tangents

2027-01-02 JST. Extension of one-missing-crop source SHA9f7f79818496318e315e18c1aa474cddf1b15b1ed9140fd5aa4f023661ef28fe and independently accepted CP1570 one-dimensional crop ruling graph (SHA2fcb244bb526ad7bc2d0f63b88b9093b27cc95a7b0976adec1329664ffbcb64f). This is a sufficient local condition for the exact CP1300/1304 mixed endpoint consumer, not a claim all cropped independence or global rank. Independent audit required. No tensor samples.

Use same true core P,F=G+1, physical factor i dimension d_i, W remaining actual factors of total ambient P/d_i, affine tangent width R_i+1 and R_i=G−d_i+1. Core order at least three and actual dimensions>=2. Let m receiver owners, m+s donor radial labels, and fixed designated receiver p among m. Choose integer k with 0<=k<=m−1 and k+1<=minimum dimension of the OTHER physical factors. Require true ordinary cropped LOWER at m−k in actual factor i reduced d_i→d_i−1 (same other factors). For k=0 this is CP1570; k>=1 allows true m cropped rank to be unknown or even mathematically non-independent.

Define exact L_k as follows:
- if W has two actual factors: L_k = k(d_i+k);
- if W has at least three actual factors: L_k = k(d_i−1).
Assume the conservative pure-spanning capacities

    m−k + k(R_i+1) + R_i <= P/d_i,        (1)
    mF+m+s+R_i <= P,                       (2)

and same original true ordinary full-core LOWER at m,m+s,m+1, original outer center/free/owner/fresh/sign and tested rank guards. Then the true directed ruling graph covers this physical factor whenever

    h < R_i − L_k.                         (3)

Proof: fix a genuine complementary direction u and its complementary hyperplane V_i0 containing the designated p_i. Place first m−k receiver labels wholly in V_i0, including p. Their true cropped independent tangent columns at m−k plus their u-slot pure W radials give (m−k)F independent columns. To see the common open and exact rank in this slot, select k extra pure W points q_1,...,q_k, each with its factor vectors distinct independent coordinates in each chosen physical complement of p_W. Possible by k+1<=minimum other factor dimension. Put their actual i-factor vector equal to u, so each is a true pure receiver owner. Fix p and these q's; by Hamming coordinate support the designated radial p_W is not in the sum of ordinary T_q in W and chosen physical tangent complement E_p at p_W. The remaining m−k−1 old pure W radials can be chosen independently modulo this sum because its dimension at most k(R_i+1)+R_i, actual pure products span W, and (1) holds. This rank-open meets true cropped ordinary independence on the same irreducible first m−k owner chart with p fixed by physical GL. Hence no independent normal or unrelated coefficient model has been used.

Let Q=sum of the k full W tangent spaces at q_j. If W has two actual factors B,C, in coordinates (Q) consists of all cells in the k designated rows or k designated columns, dimension

    k(B+C)−k^2 = k(R_i+1)−k(k−1).

The coordinate tangent complement E_p (row and col at p, excluding its radial) intersects Q in exactly 2k crossed cells. These are genuine coordinate row/column spaces of actual physical factors. If W has at least three actual factors, the coordinate Hamming-radius-one balls of all k+1 centers p,q_1,...,q_k are mutually disjoint (pairwise distance = number of factors >=3), hence dim Q=k(R_i+1) and E_p intersection zero.

Inside the u slot add all k true W arms of extra receiver marks and E_u=u⊗E_p. Ignore all k(d_i−1) other-direction tangent columns of the extra marks (no need for their independence). Their W-arm sum remains independent from the earlier pure radials modulo E_u exactly by the fixed common open. Thus the actual receiver tangent sum+E_u has rank at least

    (m−k)F + dim Q + R_i − dim(Q cap E_p)
       = mF + R_i − L_k,

using d_i−1=F−(R_i+1). Actual full special sum+E_u dimension at most mF+R_i, so add m+s independent genuine pure donor radials modulo it by (2). Release all restricted true marks to their unrestricted actual chart, retaining this lower rank minor by nonempty openness. Independently true original core independence at m gives full generic center L of rank mF+m+s by radial append, a nonempty open on the same chart. Therefore generic dim(E_u cap L)<=L_k.

As in CP1570, generic fixed actual labels admit a dense u-open with rank(pi_L E_u)>=R_i−L_k. Choose common generic h-plane B testing rank h on each selected good u for all factors/receivers; same finite rank-open intersection. For each generic u, (3) supplies a nonzero projected kernel vector in the actual quotient image, lift to the literal E_p direction and use original genuine ruling arc. The projected coefficient is nonzero and killed by B, so the true projection graph section contains the whole i-th ruling; as good u span all i complement, it contains the entire true i-direction tangent span. Combining all physical factors covered by these or previously accepted gates yields the original pure moving graph span and CP1300/1304 transfer. No claim of common special cropped tuples, arbitrary q projections, full expected rank outside the exact raw/physical guards, or loss estimate when k+1 exceeds available coordinate dimensions. Constant k symbolic (not rank search).
