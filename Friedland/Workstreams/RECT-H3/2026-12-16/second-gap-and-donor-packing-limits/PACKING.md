# Exact external-label packing by type profiles

This is a local combinatorial theorem. It strengthens the sufficient packing step in the internal-donor row-plane theorem; it is not a necessary condition for tangent surjectivity.

## Arbitrary width and weights

Let M≥0 be the number of external labels, B≥1 their common capacity, and let rows have positive integer weights d_u≤B and nonnegative integer quotas t_u. A row must use distinct labels. For each weight d let m_d count its rows and t_{d,1}≥…≥t_{d,m_d} be its quotas. A pattern is a vector (p_d) of nonnegative integers with p_d≤m_d and Σ_d d p_d≤B.

**Theorem.** A packing exists exactly when nonnegative integer multiplicities x_p exist with Σ_p x_p=M and, for every d and 1≤q≤m_d,
$$\sum_{i=1}^q t_{d,i}\le \sum_p x_p\min(q,p_d).$$
For q greater than floor(B/d) the right side is constant, so it is sufficient to test q=1,…,min(m_d,floor(B/d)) and q=m_d. The number of pattern variables and inequalities (apart from reading and sorting quotas) is bounded in terms of B alone. If M=0 this reduces to every quota zero.

Necessity: for each label count the rows of each weight that actually use it and take those counts as p. At most min(q,p_d) of q rows of class d can use that label, giving the inequality. Sufficiency: create exactly x_p labels with each pattern. For each weight d independently, use the integral network with source-to-row capacities t_{d,i}, row-to-each-label capacity 1, and label-to-sink capacities p_d. For a cut with a fixed q-row source-side set, minimizing over label vertices contributes Σ min(q,p_d). Thus the inequalities imply full flow for each type. Superimposing flows respects capacity because the label received at most p_d rows of type d. Note that profiles describe capacities, not compulsory uses, in this direction. There is no simultaneous geometric constraint omitted: the parent theorem needs only the sets of distinct external labels with this capacity bound, and imposes every local tangent full-rank open on the same actual parameter family.

## A closed-form exact gate for several weights

Assume a single middle weight d with 2≤d≤B/2 and any number of heavy types h>B−d, besides weight 1. The middle class may be empty. Write T_h for each heavy type's total quota, T_H=Σ_h T_h and N=M−T_H. Each heavy quota must be ≤M, and T_H≤M is necessary and sufficient for placing the heavy rows alone, since each heavy use must occupy a unique label. No middle row can use any of those heavy-occupied labels, and the distribution of their residual capacities B−h is fixed. If N=0 all middle quotas must be zero. Otherwise each middle quota must be ≤N; with T_d=kN+s (0≤s<N), it is necessary and sufficient for the middle class alone that dk≤B and d(k+1)≤B if s>0. A single cycle of all N free labels gives loads k or k+1. For any other placement on the free labels, the balancing inequality for concave functions gives
$$\sum_{\ell\text{ free}}\min(q,B-d n_\ell)\le (N-s)\min(q,B-dk)+s\min(q,B-d(k+1)).$$
Here n_ell counts middle rows using label ell; transferring one from a count at least two bigger to the smaller count weakly increases this sum for every q. The cycle realizes the maximum simultaneously and does not require any inter-row reuse of a given label within a row. Add Σ_h T_h min(q,B−h) to get the maximal unit Hall capacity. At N=0 use just the heavy contribution. There is a packing exactly when these maximal capacities cover the prefixes of unit quotas. The same proof with no middle class applies to any selection of weights h>B/2 besides 1.

For minimal quotas of the internal-donor tangent bound, every unit quota equals t=(c−n)_+. Thus if m is the number of unit rows, the whole Hall test is just m t≤F(m), since F is concave and F(0)=0. A heavier row in cluster i has quota (c−n+ceil((d−1)v_i/d))_+, where v_i=n−n_i. To see this, when c≥n_i substitute Q_i=c−n_i into max(0,Q_i−floor(v_i/d)); when c<n_i both formulas give zero because ceil((d−1)v_i/d)≤v_i.

## Divisibility chains, with no profile search

If distinct positive weights form a divisibility chain, there is an exact deterministic algorithm: process rows in nonincreasing weight order and assign each quota to distinct labels of least current load. If a quota exceeds M reject. Otherwise test the final maximum load against B. Ties may be broken arbitrarily.

For an integer load vector x in units of the current weight, put φ_j(x)=Σ_i(x_i-j)_+. Adding one to the t smallest entries produces a vector G_t(x) with
$\phi_j(G_t(x))=\max\{\phi_j(x),\phi_{j-1}(x)+t-M\},\qquad j\in\mathbb Z.$
Indeed exactly max(0,t−#{i:x_i<j}) chosen entries are at least j and increase the sum. Any other placement adds at least that many to every threshold excess. Therefore the least-load update minimizes all threshold excesses, and the displayed formula is monotone in the previous threshold excesses. Since excess functions interpolate linearly between consecutive integers, this ordering holds at every real threshold. At the next weight, all earlier loads are integral in those units by divisibility; dividing by the new weight rescales the threshold axis and preserves the ordering. Induction compares the greedy result with every other feasible or infeasible placement for the same rows. If any placement fits B, its excess at threshold B is zero, hence so is the greedy excess in original units.

### Two exact applications on actual H3 blocks

- (a,b,c)=(9,10,21) has (R,E)=(50,40). Use two width-3 blocks, clusters (s,e)=(8,9),(1,3), and one width-4 block, clusters (6,8),(2,4),(1,4). Both total widths and deficits match. In a width-3 block the positive weights are 3,2 and seven 1s, with quotas 16,6 and seven 6s, on M=35 labels. The heavier uses occupy disjoint labels, leaving 6 labels of capacity 1 and 13 of capacity 3. The lines need 42 total and have 45 slots; their equal quotas give the endpoint criterion. In the width-4 block there is one 4-plane of quota 16, two 2-planes of quota 3 and two of quota 9, plus four lines of quota 1. On M=30 labels, the 16 heavy uses leave 14 labels for the 24 two-uses. These are balanced at one or two uses, leaving eight unit slots, enough for four lines. The pinned cyclic completion fails on these block plans; no claim is made that the triple is new relative to other H3 methods.
- (a,b,c)=(25,36,69) has (R,E)=(486,414), and c is maximal at fixed R. Use nine width-4 blocks, each with three clusters (1,4), two clusters (3,5), and four clusters (4,6). Per block e=46, n=54, M=432. The chain has three 4-planes of quota 56, four 2-planes of quota 39, eight 2-planes of quota 37, and ten lines of quota 15. The heavy planes occupy 168 disjoint labels. On the other 264 labels the 452 two-uses leave 76 labels with two units free. These allow the 150 line uses. The pinned cyclic method over all M labels assigns at least one two-use to each label and hence overloads the heavy labels. Both examples are actual tangent certificates by the internal-donor theorem; neither uses sampled ranks.

## Scope

The profile inequalities are equivalent to the combinatorial packing for fixed block width, row weights and quotas. They do not guarantee any compatible widths, cluster sizes, or deficits summing to E. Eliminating that remaining choice uniformly over the outstanding H3 dimensions is open.
