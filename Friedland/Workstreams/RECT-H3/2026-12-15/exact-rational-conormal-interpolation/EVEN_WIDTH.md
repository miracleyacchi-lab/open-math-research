# Exact interpolation for every even block width and every independent-mark count

**RECT-H3, paper-level partial result.** This proves the exact threshold for an arbitrary even block width, with general middle factors rather than a prescribed donor network. The mark count need not be less than twice the width (see §6). It does **not** assert that the full conjecture is solved.

Starting points: the conormal cell model and strip theorem in [8cc0f1f](https://github.com/miracleyacchi-lab/open-math-research/tree/8cc0f1f7bdddc9a136457577ac5e8a352239ec99/Friedland/Workstreams/RECT-H3/2026-12-15/matroid-dense-network) and the matching construction in [26c7772](https://github.com/miracleyacchi-lab/open-math-research/tree/26c7772192a16dd011db5b7f3d525ad4f7f314e3/Friedland/Workstreams/RECT-H3/2026-12-15/segre-matching-core). The new ingredients are **staged cross-rectangle elimination**, **projection to the actual remaining coordinates**, and **pairing the mixed constraints before equitable edge coloring**. The last step avoids rounding separately in the two kinds of cells.

## 1. Statement and normalization

Over C let the three factor dimensions be A,h,d, let h be even, and take h≤K≤min(A,d) and K≤n≤Ad. Select K full Segre tangent spaces and n−K additional middle arms x⊗C^h⊗z, with all parameters general. Their sum fills the tensor space if and only if

    h E ≤ K L,     E = Ad − n,   L = A + d − 2.             (1)

For applications n is the global expected rank; the additional arms come from the other blocks. If K=h the elementary single-slice calculation also applies. The main proof treats h=2q≥4, h<K<2h; §6 extends the range.

Normalize the K marked pairs in the first and third factors to corresponding coordinate vectors. Write H for the middle dual, and λ_i in H* for the marked middle vectors, chosen full spark (any h independent). The unknown conormal array G has entries in H. The K marked diagonals are zero. In any off-diagonal cell, impose λ_i(G)=0 for each marked endpoint i; thus there are two conditions at a marked–marked cell and one at a mixed cell. Extra arms impose actual evaluations G(x,z)=0. Before those evaluations the dimension is h(Ad−K)−KL, which gives necessity. It suffices to annihilate the conormal using Ad−K−floor(KL/h) extra evaluations.

First kill the unmarked corner by coordinate evaluations. Write A+d−2K=th+s, 0≤s<h. Reserve s unmarked indices (any mixture of rows and columns) for the core calculation. Solve the core and these s indices with all other unmarked coordinates in the evaluation set to zero. Only **after this**, handle the t disjoint h-index mixed strips. Each such strip uses hK−K evaluations, by the prior exact strip theorem applied to full-spark λ. Directly: group h copies of each label into K groups of h distinct labels (cyclic order). A scalar kernel given by these indicators kills the strip, and §2 realizes the open rank condition on the h-by-K rectangle. Actual evaluations use the same marked parts of x,z and the selected source coordinates in their unmarked parts; contributions from core and corner already vanish.

## 2. A rank-one projection lemma

Let S be any set of N remaining cells, with bipartite row–column support graph on v incident vertices and g nonempty connected components. If 0≤b≤v−g−1, the kernels of N−b actual scalar evaluations restricted to S are Zariski dense in Gr(b,C^S). In particular an open injectivity condition on this Grassmannian can be tested at **any** convenient b-plane. This does not assert that the convenient plane itself is realized by evaluations.

Indeed write p(x,z)=(x_i z_j) on S. These vectors span C^S by the coordinate choices; at nonzero parameters the derivative has rank v−g, since its kernel consists of opposite logarithmic rescalings on each component. The derivative image contains p. Set m=N−b. For m general parameters the p_i are independent. For each i, their span U plus the derivative image at i equals C^S: fixing parameter i first, m−1≥N−(v−g) remaining general points span the quotient by that derivative image. Intersect these finitely many nonempty opens. The differential of the span map to Gr(m,C^S) is now onto: varying parameter i alone sends basis vector p_i arbitrarily into C^S/U while fixing the other basis vectors. The submersion theorem gives a nonempty analytic open in the image, hence Zariski density. Pass to annihilators.

Consequently, if b disjoint groups of cells each carry h distinct endpoint labels, take the b independent scalar indicator arrays. A conormal in their span tensored with H is constant on each group, and its value there is killed by h independent λ's. Hence it vanishes. Injectivity persists on a nonempty open by minors and §2 supplies N−b actual evaluations. One may ignore unused cells in forming these groups: the test kernel is zero there.

## 3. Eliminate the exterior first

Put K=2q+D with 1≤D<2q. If D≤q partition the labels into parts of sizes q and m=q+D. If D>q use q,q,m with m=D. Eliminate all directed rectangles between different parts, with the option of retaining one specified direction between two parts. Every eliminated rectangle is q-by-u or its transpose, u≥q. It splits into u disjoint matchings of size q by cyclic shifts. Each has 2q=h distinct labels because the parts are disjoint. The rectangle has projection bound q+u−2≥u. By §2, qu−u actual evaluations supported inside the rectangle kill it. This uses the exact dimension budget on each such rectangle, so no rounding is lost.

Let M count the remaining marked off-diagonal cells. There are also sK mixed cells. The savings required from these N=M+sK cells are precisely

    b = floor((2M+sK)/(2q)).                               (2)

Indeed the initial total number of endpoint constraints is KL, and each removed rectangle or full strip accounts for an integral multiple of h. We need (i) enough groups for (2), and (ii) b within the projection bound.

## 4. Pair the mixed cells and balance the colors

Make a multigraph on the K labels with one edge per remaining marked off-diagonal cell; opposite directed cells are parallel edges. Suppose this multigraph has a proper C-coloring and set

    ε = 1 if bq−M > s floor(K/2), else 0.

If C+s+ε≤b, we can obtain b groups as needed. Each mixed cell is a singleton label, with s copies per label. Pair these singletons into edges as follows. With s additional colors use s maximum matchings on K labels. If ε=1 then K is odd. Choose different unmatched labels for all s matchings (possible since s<h<K), and pair the s remaining labels in one extra color, dropping at most one singleton. This provides at least bq−M new edges by (2), each using its own actual mixed cells.

The resulting multigraph has a proper coloring with at most b colors and at least bq edges. Add empty colors if necessary. Balance the classes until their sizes differ by at most one: whenever the largest exceeds the smallest by at least two, their union contains an alternating path with one more edge of the larger color, since its components are alternating cycles or paths. Swap colors on it. The sum of squared sizes decreases. Now every color contains at least q edges. Select q and expand paired edges back to singletons. The resulting disjoint groups each carry h distinct labels, as required.

## 5. Verifying both inequalities

Write χ(u)=u−1+(u mod 2), an available edge-color count for a complete graph on u vertices, by the round-robin factorization (adjoin a dummy for odd u). Each remaining within-part doubled clique therefore costs at most 2χ(u) colors; disjoint parts reuse colors. In the bipartite support graph of §2 the off-diagonal square of size u≥3 is connected, and a square of size 2 has two components. When s>0 the mixed cells connect everything. The projection cap is 2K+s−g−1.

The following estimates cover q≥16. Smaller q use only the elementary finite integer comparisons below.

* **D≤q, remove both directions.** M=q(q−1)+m(m−1), M/q=2m−2+D(D−1)/q. Use C=2χ(m). Since s<2q and D≤q,
  M/q+sD/(2q) < 2m−2+(q−1)+q = 2K−3.
  This proves the cap. If m is even or D(D−1)≥2q then M≥Cq. Thus b≥C+s. If ε=1 then bq>M+s floor(K/2)≥(C+s)q, giving the extra color as well.
* **D≤q, m odd, D(D−1)<2q.** Retain one of the two exterior rectangles. Now M/q=3q+3D−2+D(D−1)/q. Since D<1+√(2q) and q≥16 we have 2D+2≤q, and M/q+sD/(2q)<2K−2. The support is connected. The multigraph is a full simple clique plus the two disjoint within-part cliques, so C=χ(K)+χ(m)≤3q+2D suffices for D≥2, and M≥Cq as above.
  For D=1 use C=3q+1=M/q. Here q is even because m is odd. Add a vertex to the smaller part, obtaining the graph on two equal odd parts of size w=q+1 with doubled within-part edges and single cross edges. Color the doubled cliques simultaneously with 2w rounds of near-perfect matchings. In the first w rounds pair the two unmatched vertices by the identity cross matching; in the other w use a cyclic shift. The remaining cross edges are the other w−2 cyclic shifts. This gives 3w−2=3q+1 colors; delete the added vertex.
* **D>q.** Remove all directions. Write m=q+r, 1≤r<q. Here M/q=3q+2r−3+r(r−1)/q, C=2χ(m)≤2q+2r, so M≥Cq. Since sD/(2q)<q+r and r(r−1)/q<q−1, M/q+sD/(2q)<2K−4. This proves the cap even with three components.

For 2≤q<16 the accompanying arithmetic script checks all 4,718 triples (q,D,s), without any rank experiments. For D≤q it tries both choices; the one-direction C=3q+1 when D=1 also works for odd q by the ordinary χ(K)+χ(m) bound. When q=2,D=3 one may keep a single directed 2-by-2 rectangle between the two small parts, leaving M=14. The four small labels form a simple clique plus a perfect matching (4 colors); the other three form a doubled triangle (6 colors). The support has two components when s=0: the retained rectangle joins both off-diagonal 2-by-2 supports. The script counts the extra components of all other size-two parts explicitly.

This completes (1) for h=2q≥4 and h<K<2h.

## 6. Extension to every K≥h with K≤min(A,d)

For K≥4q and q≥2 write K=pq+r with p≥4 and 0≤r<q. Use p−1 parts of size q and one of size m=q+r. Remove all directed cross rectangles. Then

    M/q = K−p+r+r(r−1)/q,
    M/q−2χ(m) = (p−2)(q−1)−2(m mod 2)+r(r−1)/q ≥ 0.

Thus the coloring works as before. With D=K−2q we have
M/q+sD/(2q)<2K−p−1, since r+r(r−1)/q<2q−1. This suffices unless q=2 and s=0. In that case M/q=p+2r and there are at most 2p components, giving cap at least 2p+2r−1.

For K=h choose the middle labels as a basis. Each component must vanish on its entire marked row and column. On the remaining (A−1)-by-(d−1) rectangle it receives n−1 scalar cuts from all other points, including the K−1 other marked diagonals. These jointly have maximal rank generically: after the K−1 coordinate diagonals, the general points can span the rest by coordinate choices. Condition (1) is exactly n−1≥(A−1)(d−1). Intersect the finitely many resulting opens.

For h=2 and K>2 the marked core is identically zero, since every pair of λ's is independent. The full strips work as in §1. The possible last single mixed index gives a one-by-K rectangle, on which arbitrary scalar evaluations are actual products. Pair its K labels into floor(K/2) disjoint groups to attain the bound. This proves the statement in §1.

## 7. Use and limits for RECT-H3

If one can partition a tensor axis of length c into even widths h_j, choose h_j≤K_j≤min(A,d) with sum at most n and h_j(Ad−n)≤K_j(A+d−2) in every block, then the full tensor is covered. One may add width-one blocks using their usual matrix criterion n−k≥(A−k)(d−k). Put each designated point's middle vector in its block, and count any unassigned points only by their middle arms. For each block the required conditions hold on a nonempty open of the same irreducible factor space; intersect them. This is an actual Jacobian construction, so the usual nonzero minor and degree bound 2Adc give the prescribed integer grid, fixing all factors before a universal tensor.

For instance, put h=2q≥4, K=h+1, A=K and d=hT−K+2 with T≥2. Set c=h(A d/(h+1)−T)=h(d−T) and n=K(d−T). These expressions give n/c=K/h but **one still needs d−T separate blocks**, not one. Each has width h and K marks, with E=KT and L=hT exactly. For T≥3 we have A≤d<c<(A−1)(d−1), n=Adc/(L+c) integral. This illustrates a zero-slack construction, not a claim of historical novelty for each format.

The earlier matching obstruction applied to a particular sufficient bound, not to full blocks. Here we pass beyond that bound with general full-spark middle labels. No conclusion is drawn for fixed structured donor labels that are not full spark, for odd widths, or for global formats where exact mark budgets cannot be met by the available blocks. No Lean verification or official submission is claimed.

### Arithmetic replay (Python 3)

```python
"""Finite bookkeeping for the projected-core proof, not a tensor rank search."""
def candidates(q,D,s):
    K = 2*q+D
    def chi(m):return m-1+m%2
    def comp(m):return 1+int(m==2)
    def test(M,C,g):
        b=(2*M+s*K)//(2*q)
        cap=2*K+s-1-(1 if s else g)
        extra=int(b*q-M>s*(K//2))
        return C+s+extra<=b<=cap
    if D<=q:
        m=q+D
        M=q*(q-1)+m*(m-1)
        yield test(M,2*chi(m),comp(q)+comp(m))
        C=3*q+1 if D==1 else chi(K)+chi(m)
        yield test(M+q*m,C,1)
    else:
        m=D
        M=2*q*(q-1)+m*(m-1)
        yield test(M,2*chi(m),2*comp(q)+comp(m))
        if (q,D)==(2,3): yield test(14,6,2)

if __name__=="__main__":
    checks=0
    for q in range(2,16):
        for D in range(1,2*q):
            for s in range(2*q):
                assert any(candidates(q,D,s)),(q,D,s)
                checks+=1
    print(checks, "small bookkeeping cases passed")
```

Observed: `4718 small bookkeeping cases passed`.
