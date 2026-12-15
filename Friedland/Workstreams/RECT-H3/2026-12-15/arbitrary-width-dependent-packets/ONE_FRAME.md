# Arbitrary-width local interpolation with a dependent frame

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Partial paper proof; no formal verification. Research comparison base 963f760c933b100ebaf400fa05ec6a0b26e84ac1. Unlike independent-point criteria we exceed the short axis by one, with no padding of the longer axis.

**Theorem.** For any h≥4, K=a+1≥2h and b≥K, K generic full tangents and T generic extra third-axis arms in a by b by h span if and only if

    hT ≥ hab−K(a+b+h−2).

## 1. Frame and whole groups of unmarked columns

Use a frame x_1,...,x_K in X=C^a with Σ x_i=0, the first K basis columns of C^b and full-spark third factors λ_i in H*, H=C^h. Each conormal column is a map X→H described by values v_i on x_i with Σv_i=0, λ_i(v_i)=0, of dimension M=(h−1)K−h. A marked column j also satisfies v_j=0 and takes values in H_j=ker λ_j, hence has dimension N=(h−2)(K−1)−(h−1). An extra arm tests a linear combination of columns at one common x∈X. Necessity is dimension counting.

A group of h unmarked columns costs M tests. In C^h⊗X* use a scalar kernel of dimension K. A generic such kernel is achievable by the product-span dominance lemma of [exact-rational §1](../exact-rational-conormal-interpolation/PROOF.md) on the full h-by-(K−1) rectangle: K<h+K−2. To see that a good kernel exists, span K products c_l⊗u_l where the c_l are full spark and u_l has nonzero frame evaluations on h consecutive cyclic indices starting at l, summing to zero, and zeros elsewhere. For any conormal Σ_l c_l⊗u_l⊗w_l, evaluation at x_i followed by λ_i forces each active λ_i(w_l)=0 because the h active c_l are independent. Thus every w_l vanishes, also proving independence of the K products. Goodness is open. Remove such groups, leaving d<h unmarked columns.

## 2. Primary and secondary tests

Use floor(M/h) individual probes on each remaining unmarked column; its scalar residual demand is R=M mod h. For the K marked columns use primary probe counts q_j differing by at most one with total

    Q = ceil((KN+dR)/h).

Each such probe on column j also has one optional secondary column l≠j. With the same generic x use the product test G_j(x)+εG_l(x). Its limiting equations after one row division are G_j(x)=0 in H_j and λ_j G_l(x)=0: apply λ_j and divide by ε, then set ε=0. Without a secondary take only the H_j equations. It suffices that this limit kills all columns. Column j needs m_j=N−(h−1)q_j scalar secondary probes. Add an unconstrained dummy demand hQ−KN−dR, representing unused secondaries.

For a marked target j put n=K−1, D=K−2−q_j, H'=H_j. For an unmarked target put n=K, D=K−1−floor(M/h), H'=H. After its primary and sum constraints, write its n remaining values as F u_i where F:C^D→H' is unknown and the u_i are generic vectors up to nonzero rescaling. Indeed the primary vectors have arbitrary coefficients on the frame, so the kernel of the primary and sum rows is a general D-plane in the sum-zero hyperplane. Conversely generic n vectors of dimension D<n can be individually scaled so their sum is zero (their relation space is contained in no coordinate hyperplane). The remaining equations are the n original forms λ_i F u_i and all secondary λ_p F u' from primary columns p, the latter with freely generic u' from distinct probes; the initial n vectors omit j in a marked target. Rescaling u_i does not affect independence. The total is D·dim H' equations. They are independent if each λ_i occurs at most D times: place the occurrences consecutively by label into cyclic bins 1,...,D, giving dim H' distinct labels per bin, then specialize the corresponding vectors to those basis vectors. Full spark persists on H_j for labels other than j. These nonempty open conditions intersect for all targets despite using the same x in both parts of each probe.

## 3. The integer schedule

Each marked primary row p supplies q_p secondary slots, forbidden only at its own column. Per edge use capacity D−1 at target columns, allowing for the original occurrence; dummy capacity is unrestricted. These demands sum to Q. We exhibit a fractional transportation, hence an integral one by flow integrality.

Write q_0=floor(N/h). Here q_0=K−2−ceil((2K−3)/h)≥2. Also

    floor(N/(h−1))−N/h ≥ ((h−2)K−h²+3)/(h(h−1)).

For h≥5 this is ≥(h−3)/h≥(h−1)²/(2h²)≥dR/(hK); for h=4,K=8 use R=0, and for h=4,K≥9 the same comparison follows directly. Thus q_0≤q_j≤floor(N/(h−1)), m_j≥0. Capacities D−1 are ≥2 at marked targets since ceil((K−1)/(h−1))≥3, and ≥1 at unmarked ones since D=ceil(K/h).

Initially distribute each marked demand m_j uniformly over the K−1 allowed rows; all other demands uniformly over K rows. Denote the largest entry by b_0. It is ≤max((q_0+h−1)/(K−1),(h−1)/K)<3/2. Every unmarked or dummy entry is <1/2. With q̄=Q/K, the load at p is

    q̄+(h−1)(q_p−q̄)/(K−1).

Its distance from q_p is <1. Transfer excess from low-q rows to high-q rows in any nonnegative amounts balancing those discrepancies. For each such pair transfer proportionally over their common allowed targets, where initial entries coincide; their common mass is at least q_0−b_0. Thus each entry changes by at most its initial value divided by q_0−b_0. If b_0≤1, this multiplies entries by at most two, within all capacities. If b_0>1, the bound q_0≤K−2−ceil((2K−3)/h) forces h≥7, whence q_0≥8; the multiplier is <4/3, again sufficient. Neither case allows negative entries. This proves the schedule, costing exactly ceil((KN+dM)/h) extra arms for the remaining columns, as claimed.


## 4. Global application

For a strict H3 format, if h divides c, E/L≤(a+1)/h≤r/c and a+1≥2h, place a+1 owned points per width-h block. The other labels give r−(a+1) external third arms in every block, sufficient by the theorem. The nonzero rank opens coexist on the common first/second/assigned-third factors. Fixed integer-grid factors follow from a nonzero full Jacobian minor of degree at most 2abc. Thus actual Gale injectivity follows in this range, not necessarily for an arbitrary supplied repair kernel. No Lean or official submission.
