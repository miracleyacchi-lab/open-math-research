# Uniform rank envelope and exact carry packing

Scope: SQUARE-H2 only. Start b2667485663a954740e685ef637ef87c3dfc92bb; expected publication parent 3edfd1e69403674eeecf65d751cfdd098d1e5b81. The two intervening commits affect restricted-jet work and RECT-H2, not these inputs. Official H2 definition blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc, PR 227367 open/unmerged, mergeable=false at inspection. Exact target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. All geometric premises are the retained original ones. No old source changed, no PC polling or build, no submission.

## 1. A stronger common rank-cost bound

Use the actual cost in ResearchVerification/Friedland/SquareH2/StructuredMinrankCover.lean and exactCost in EvenCountSchedule.lean and OddCountSchedule.lean, pinned at the start SHA above. For a pair put k=m-u. For integers 0<=u<=U, 1<=G, 0<H<=k, 2(m+U)>=3H, define

A=H(m+U)-3H^2/4-U,
Z=H(2G-1+2U)-U.

For every feasible c,x,y,z in the original exactCost, even ignoring the restriction c=0 when G=1, we have

cost(k,u,G,c,x,y,z)-u <= max(0,A,Z).

Proof: n=k-c, w=x+y, t=x+y+z. Expanding the original cost gives (2G-1)c+2cu+R, where R=2ut-t^2+(n+t)w-w^2+xy. By xy<=w^2/4 and 0<=w<=t<=H-c<=n, the quadratic in w is increasing on [0,t]. Equivalently its difference from its value at t is (t-w)(n+t-3(t+w)/4)>=0. Thus R<=t(n+2u)-3t^2/4. If c=t=0, cost-u=-u<=0. Otherwise 2c+t-1>=0. Replacing u by U in the upper bound for cost-u gives
(2G-1)c+(2c+t-1)U+t(m-c)-3t^2/4.
For fixed c this increases with t on [0,H-c], since the difference between its value at H-c and at t is (H-c-t)(m+U-c-3(H-c+t)/4)>=0 by 2(m+U)>=3H. At t=H-c the expression is a convex quadratic in c with coefficient 1/4. For 0<=c<=H it is at most the maximum of its two endpoint values A,Z. This proves the claimed bound. No assumption H<=2u or 2G-1<=k-H is used. The bound is valid even if the actual largest incoming group is smaller than G, because the cost increases with G. The scalar incidence gate likewise increases with G>=1.

The proof is over ordered rationals, and all applications here have even H, so endpoint values are integers. No floating-point or floor issue. This is a sufficient bound, not an equality for the exact cost.

## 2. One deterministic fixed carry for all pair blocks

Use the existing unshifted allocation in ../uniform-carry-and-closed-schur/PROOF.md and ../compact-carry-generation/PROOF.md. Define L=2m-2, D=a+L, r=ceil(am^2/D), v=m^2-r, sigma=rD-am^2, eps=av mod 2. The block dimensions are 2 (even a), or one 3 followed by 2 (odd a). For interior cumulative dimension b, N_b=floor(bv/L), S_b=bv-N_b L+eps; endpoints (N,S)=(0,0),(r,0). All b have parity a, S is even and 0<=S<=L. With c_b=eps inside, 0 at start and sigma at end, direct subtraction gives d v+S_prev=k L+S_next+c_prev-c_next<=k L+S_next. Here k=N_next-N_prev and the total point count telescopes to r.

For one common cap G in {2,3,4,5,6}, pack S/2 as q copies of G(G-1)/2 plus a remainder, using a minimum-cost partition of the remainder into triangular numbers g(g-1)/2 with 2<=g<G. This is the same greedy-large-block principle as the earlier 35-entry table. The size P(S,G) is qG plus the minimum sum of group sizes for the remainder. The remainder is always representable by size 2, except G=2 where it is zero. Each group is realized as an incoming group of the next block; pad with singletons to get the prescribed k. This is actual group data, not an arbitrary dimension count.

Take B=max P(S_b,G), U=max(m-k) over pairs, K=min k over pairs. Require all pair k<=m, K>=H=2G-2 and B<=K, and 2(m+U)>=3H. Set R=r-B-m. Then the sufficient uniform envelope is

R >= max(0, U^2+(2G-1)U+G^2-G, A, Z).

Indeed the scalar incidence inequality (u+G)^2-G<=r-B_actual-k is equivalent to R_actual>=u^2+(2G-1)u+G^2-G. The structured gate follows from section 1 with E=r-B_actual-k=R_actual+u. All B_actual<=B, all u<=U. The actual outgoing group bound 2G-1<=H+1 holds. All pair groups fit and the point count, carry and shared factors are unchanged.

For an odd head additionally check m<=k0, 2k0<=3m-2 and k0<=r-B. Put J=2G. If B>0, require J<m, r-B>=3m+2 and either J(2m-J)<=r-B or both r-B>=4m-4 and max(J(2m-J)+4,J(2(m-1)-J)+2(m-1))<=3(r-B-m). These are the original tripleRank gates using a common upper bound on outgoing sizes, not a new assumption of generic triple rank. If B=0 no outgoing head restriction is needed. The retained normalized triple-overmark geometry and actual local-to-global theorem are still required for odd a.

Thus a single deterministic recipe tests at most five global caps, with a linear pass over the first-axis blocks and constant-size remainder arithmetic. It uses no individual slack digits, shift values, cap vectors, or nested rank-tuple enumeration for its own verification. This is a sufficient general theorem, not a claim that it always succeeds.

## 3. An unconditional arithmetic tail for every even axis a>=14

Let a=2s+2, s>=6, and m>=M=s^3+s^2-s. Exact division gives

am^2/(a+2m-2)=(s+1)(m-s)+(s+1)s^2/(m+s).

The final summand is positive and <=1, so r=(s+1)(m-s)+1, v=(m-1)(m-s)+(s^2-1). At interior b=2i, 1<=i<=s, we have i(s^2-1)<=s^3-s<m-1. Hence N_b=i(m-s), S_b=2i(s^2-1), and k=m-s except for the terminal k=m-s+1. In particular U=s, K=m-s. There is no carry wrap.

Choose G=3, H=4. For S=6q+2t, 0<=t<=2, use q groups of size 3 and t of size 2. Then P=3q+2t<=S/2+2 and B<=s^3-s+2. Since m>=M, K-B>=s^2-s-2>=0 and K>=H, 2(m+U)>=3H. At m=M,

R>=s^4-2s^2-1.

The three nonzero uniform thresholds are s^2+5s+6, 4m+3s-12, 20+7s. At m=M the difference from the second is s^4-4s^3-6s^2+s+11>=6s^2+s+11 (s>=6). The differences from the first and third are positive using s^4>=36s^2. For larger m the lower bound on R grows with slope s, strictly larger than the largest threshold slope 4. All gates therefore hold for ALL s>=6 and m>=M, without checking individual widths or a single rank tuple. With the retained even pair realization this proves BoundedSquare(a,m), at the original r and original finite grid, on this infinite region. This region overlaps the old width-growth tail, so it is a simpler alternate route, not a newly resolved part of an open conjecture. For a=14 the threshold is m=246.

## 4. Exact regression on remaining schedules

The input is ../refined-uniform-bands/remaining.csv (blob 72726eb6b696313c7ea241867bba60fda643c7ca), using only the first two integer columns. This was the 312-format remainder of the original 880 scheduled formats (385 removed by the first uniform theorem, another 183 by refined bands). An exact integer JavaScript implementation of the new fixed carry and rank envelope checked every format and independently enumerated every feasible c,x,y,z in each accepted pair using the ORIGINAL cost, not the envelope. All numbers in this audit are exactly representable integers. Results:

- 197/312 successful formats (112 even, 85 odd), 115 not covered by this sufficient recipe.
- Smallest successful cap counts: G=2:23, G=3:67, G=4:105, G=5:2, G=6:0.
- 2007 actual pair gate checks and 311290 feasible rank tuples, all passed.
- The remaining inventory would be 115 individually encoded schedules, if the new arithmetic theorem and coverage are formally integrated: 86.9% fewer than the original 880. The 107 literal-anchor formats are separate and not affected.
- For the 197 formats, replace 1182 stored code scalars by the fixed carry algorithm (plus the existing dispatch list or a proved range dispatcher). No new rank computations or matrix data. No claim of a measured reduction in the 2854 active dependency files or 35.1 MB archive; these are architecture counts.

Reproduction: python3 verify.py /path/to/open-math-research. The full Python replay is supplied but was not executed in this session; the independent JS run is the executed audit. In contrast to the finite coverage counts, sections 1 and 3 are general mathematical proofs. Failed sufficient tests are not counterexamples. The old 115 codes and the literal-anchor route remain available. No complete simplified exact H2 Lean proof, kernel verification, full dependency closure, or official checker yet. The previous even/odd geometry and triple head integration must still be checked; no strengthening of the existing geometric assumptions is inferred. For context see Abo-Ottaviani-Peterson, Induction for secant varieties of Segre varieties (2009), https://arxiv.org/abs/math/0607191; the present arithmetic envelope does not assert their inductive method resolves the exact target.
