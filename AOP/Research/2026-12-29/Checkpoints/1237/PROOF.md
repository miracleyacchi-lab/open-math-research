# Exact equitable high-cell roster with balanced third planes too

2027-01-01. Strengthens the earlier cyclic phase roster by balancing BOTH all three axis fibers AND the total populations of third-factor slabs. Pure integer theorem, no tensor sweep. No claim of mixed-sign geometric rank transfer.

## Balanced bipartite multigraph coloring lemma

For any bipartite multigraph with parts U,V and positive integer L, there is an L-coloring of its edge copies (not necessarily proper) such that:
1. For each pair (u,v), the counts in any two colors differ by at most1.
2. For each vertex, the incident counts in any two colors differ by at most1.
3. The total edge counts in any two colors differ by at most1.

Proof: among all finite colorings minimize lexicographically the triple consisting of (sum of squared per-pair per-color counts, sum of squared per-vertex per-color degrees, sum of squared total per-color counts). First optimality forces 1: if two counts at same endpoint pair differ by≥2, recolor one copy from larger to smaller, strictly decreasing first objective.

Fix any two colors red,blue. Cancel at each endpoint pair equal numbers of red and blue copies, leaving at most one unmatched edge (by 1). Direct red unmatched edges from U to V and blue from V to U. The divergence out−in at a vertex u∈U is red degree minus blue degree, and at v∈V is the negative of this difference. Swapping the colors along any simple directed path changes each used endpoint pair by moving its sole unmatched edge to the opposite color, hence preserves the first objective. At interior vertices the color-degree counts stay fixed. At path start/end, the swap decreases divergence magnitude when start has positive divergence and end negative.

If some absolute color-degree difference is≥2, then some vertex has divergence≥2 or ≤−2. There exists a directed path from a positive-divergence vertex to a negative-divergence vertex having that given vertex as an endpoint. Indeed from a positive-divergence vertex, the reachable set has no outgoing edges, so its sum of divergences is nonpositive and contains a negative vertex; dually for a negative given vertex by reversing all edges. Choose simple path. Each endpoint shifts red/blue counts toward equality by one, reducing its squared sum strictly at the endpoint difference≥2 and not increasing it at the other endpoint (difference≥1). This contradicts second optimality. Thus 2.

Now suppose total red−blue edge count T≥2 (reverse color names if needed). Decompose directed unmatched edges into directed cycles and directed paths from positive- to negative-divergence vertices, each unit of divergence used once as endpoint. Such a decomposition follows successively taking a simple path from a positive source to a reachable negative sink, deleting path edges, then decomposing remaining zero-divergence graph into directed cycles. The sum of divergences over U equals T. A path from U to V uses one unit of positive divergence on U, a V→U path one unit of negative divergence on U, same-part paths net zero, cycles net zero. Hence at least one U→V path exists, with one more red edge than blue. Swapping its colors preserves pair objective, and vertex objective (all nonzero endpoint degree differences are now exactly1 by 2, so the squares just swap). It shifts total counts red→red−1, blue→blue+1, strictly decreasing third objective because T≥2. Contradiction. This proves 3 and lemma.

## Roster theorem

Let J,F,L positive slab counts and 0≤H≤JFL. Put p=H/(JFL), q=floor(H/(JF)), r=H−qJF. Construct bipartite multigraph on J×F endpoint pairs: every pair multiplicity q and add one to exactly r pairs in an equitable simple bipartite roster (cyclic phase construction from earlier equitable threeway theorem with L=1; thus vertex degrees in added graph differ by at most1 within each side and are floor/ceil of r/J or r/F). Then each pair has multiplicity floor/ceil(pL), ≤L. Vertex total degrees are floor/ceil(pFL) on J side and floor/ceil(pJL) on F side.

Apply balanced coloring lemma with L colors. Declare physical cell (j,f,b) high iff endpoint pair (j,f) has a copy of color b. Each pair/color count≤1 since total pair multiplicity≤L and color counts differ≤1, so actual binary roster with H high cells. Fixed (j,f) b-axis fiber count equals pair multiplicity floor/ceil(pL). Fixed (j,b) f-axis fiber count equals per-color degree on vertex j, which is floor/ceil(vertex total degree/L); because vertex total degree is floor/ceil(pFL) and L integer, these lie in {floor(pF),ceil(pF)} (rounding a real number to adjacent integers before dividing by integer L cannot cross an integer boundary beyond its immediate floor/ceil). Likewise j-axis fibers. Total high count of plane b equals total edges of color b, floor/ceil(H/L) by property3.

Hence exact H with fully equitable one-axis fibers and third plane totals simultaneously for all J,F,L. No coprimality or aspect restrictions. This is an existence proof; lex minimum can be effected by strict integer potential descent via the same pair recolor/path recolor operations, not tensor rank computation.

## Consequence for true line signs

Physical core A=2J,B=2F,C=2L and last D; S=A+B+C+D−3. Ordinary per-plane count R_b=2JF+H_b, R=2JFL+H. Literal number of tangent columns in third line b equals R_b(S−C)+2R: every internal owner contributes S−(C−2) and every external owner contributes2. Ambient per-line dimension=2ABD. Let theta=(2ABD−2R)/(S−C) (S−C>0). The condition that ALL plane raw counts have lower sign is exactly R_b≤theta, for upper sign R_b≥theta. Necessity of a same-sign integer roster is R≤L*floor(theta) lower or R≥L*ceil(theta) upper. Our equitable roster with R_b floor/ceil(R/L) realizes the respective sufficient sign conditions as well, without losing any equitable fiber arithmetic. Thus these inequalities are EXACT for possibility of same-sign plane populations (not sufficient alone for actual tensor rank, colored routing still needed).

If they fail, no rearranging t=2/3 ordinary integer counts among whole third slabs can repair the sign obstruction; actual interline transfer or different geometry is necessary. In particular L*theta=R+(ABCD−RS)/(S−C), exposing the exact rounding problem at critical R. This theorem makes no claim that all critical R satisfy the sign conditions, nor any unrestricted unconditional AOP theorem.
