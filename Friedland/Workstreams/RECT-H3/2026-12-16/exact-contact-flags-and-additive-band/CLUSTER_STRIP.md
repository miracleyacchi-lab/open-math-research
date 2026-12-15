# Multiple inactive clusters: a growing interval of E

**M.** Keep w≥3, 2≤s≤w+1, A=(w+1)s, D=A−w, κ₀=(B+w−2)/(w+1), M₀=wκ₀−w+2, J=(w+1)M₀. Suppose κ₀>2wD. For any strict long-axis format with

    E = s(B+w−2)+j,    0≤j≤s−2,

H3 holds. In particular no congruence condition on B is needed. For each such j the format actually occurs at the maximal integer C_j=floor((AB−E)L/E), with the required critical rank. Both the layer index and the number of interleaved offsets covered can be unbounded. This result has no finite verification dependency.

## Geometry of the layout

Use s clusters of size w+1, of which s−j are active (type t=0) and j are inactive (type t=1). In each cluster take the K_g's balanced to one unit with sum B+w−2+t, so every K_g lies between κ₀−1 and κ₀+1 inclusive. Put M_g=B−K_g. In particular M_g≥M₀−1, M_g≥K_{g'}+1 and K_g≥3 in the stated range. Each full set consists of the other w cluster members; the same subtraction as in the preceding cluster criterion gives d_h=1−t. Cluster size in labels is J−t and the total is R=sJ−j.

Direct the residual labels of active clusters to other clusters, possibly with waste. The required count at g of type t is the positive part of

    x_g = K_g (C−J+t) − ((D−1) M₀−j+t).

A nonpositive remaining third length needs no assignment. For any multiset of destinations delivered by one active cluster, concatenate identical colors together and pad with waste to size J. Cut at the source sizes. All colors are off the full sets. A single nonwaste color alone uses the d=1 G49A/G51 tests; a true split always has a repeated color since M₀−1>A+1 (from κ₀>2wD), so use the repeated-pair rule. Thus a cluster flow actually realizes the tangent-space conclusion via G67-V/S.

There are s−j≥2 active supply nodes of capacity J. Each target cluster accepts from all active nodes except itself, with no other edge cap. It suffices that total demand be at most (s−j)J, that each active cluster demand at most J, and each inactive cluster at most 2J. Indeed any two distinct target clusters jointly see all supply nodes, while one sees all except possibly itself. These are the full cut conditions under the stated sufficient inequalities; integral max flow gives integer counts.

## Verification at the largest C

Put κ=κ₀+j/A and δ=w−2+j/s. Then E=Aκ, R/A=wκ−δ, L=(w+1)κ+D−j/s, so

    C_j = wL−(w−2)(w+1)−α,
    α = ceil( j(w+1)/s + δ(D−j/s)/κ ).

Here 0<δ(D−j/s)/κ<1 and j(w+1)/s≤w−1, hence 1≤α≤w. The integer C_j has the prescribed critical rank: 0≤RL−EC_j<E=Aκ≤(w+1)^2κ<L+C_j. For the last strict inequality, subtract (w+1)^2κ: the difference is (w+1)(D−w+2−j/s)−α>0. Also B>A, C_j>L, and E>L, whence C_j<AB−L<(A−1)(B−1). These follow directly from D≥w+2 and κ₀>2wD. The offset from layer s−1 is (w+1)κ₀−(s−1)D+j>0, and f(s)−E=s(D−s+1)−j>0.

At C=C_j, ell_t=C_j−J+t=wD−α+t>0, and the raw per-target count has the form

    x_g = (w−α+t)κ₀ + e_g,
    e_g = (K_g−κ₀)(wD−α+t) + (D−1)(w−2) + j−t.

We have

    |e_g| ≤ wD+(D−1)(w−2)+max(1,j) ≤ 2wD−2D+1 < κ₀−D,

since j≤s−2≤w−1 and 0<wD−α+t≤wD. If α≤w−1, all x_g are positive. Their sum is (s−j)J−(RL−EC_j) by substitution, at most the total supply. If α=w, every positive part is at most (t+1)κ₀−D, so their sum is bounded by

    (w+1)[(s+j)κ₀−sD] ≤ (s−j)(w+1)M₀,

because (s+j)/(s−j)≤s−1≤w and sD≥(s−j)(w−2). This proves the total cut even after clipping negative counts.

For an active cluster, when α≤w−1 all raw counts are positive, and the sum is

    (w+1)[(w−α)κ₀+(D−1)(w−2)+j] ≤ J

because ακ₀≥D(w−2)+j. When α=w the clipped sum is ≤(w+1)κ₀<J. Finally an inactive target has positive part ≤(w+1)κ₀ since α≥1 and |e_g|<κ₀. Thus a full inactive cluster needs at most (w+1)^2κ₀≤2J, as (w−1)κ₀≥2(w−2). This proves every required cut. At smaller C with the same E each target's demand can only decrease. The cluster layout and the genuine rank theorem therefore give H3 as claimed.
