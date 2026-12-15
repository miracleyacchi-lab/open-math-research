# Arbitrarily many dependent marks: a width-uniform local theorem

Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Partial paper proof, not a formal verification. Research comparison base 963f760c933b100ebaf400fa05ec6a0b26e84ac1. We exceed the first transverse dimension by an arbitrary number of marks, not just one. The numerical sufficient hypothesis is not claimed sharp.

**Theorem.** Let h≥3, a+1≤K≤b and N=(a−1)(h−1)−(K−1)≥2h(h−1). In a by b by h, K actual generic affine Segre tangents and T generic extra third-axis arms span if and only if

    hT ≥ hab−K(a+b+h−2).

Here K−a is not bounded by an absolute constant; for instance h=4, K=2a works for every a≥26 and b≥2a.

## 1. Variables and unmarked groups

Use generic x_1,...,x_K in X=C^a, distinct basis columns of C^b and full-spark third factors λ_i in H*, H=C^h. An unmarked conormal column is a map G:X→H with λ_i G(x_i)=0 for all i; it has dimension M=ah−K. A marked column j also satisfies G(x_j)=0 and takes values in H_j=ker λ_j, hence has dimension N. Indeed in each case the scalar equations on the unrestricted map are independent: allocate at most dim H or dim H_j distinct covectors per domain basis vector, specializing the input vectors to those basis vectors, using full spark (restricted to H_j omit j). Each column uses a nonempty open on the same irreducible data, so these hold together. An extra arm tests a linear combination of columns at one common x. The lower bound is dimension counting; KN+(b−K)M=hab−K(a+b+h−2).

A group of h unmarked columns costs exactly M tests. For this open condition alone, specialize floor(K/h)−1 groups of h labels each to distinct basis directions of X, killing those entire directions by full spark. This leaves a'=a−floor(K/h)+1 transverse dimensions and K'=h+(K mod h) labels. Since M=N+a+h−2≥h², one has a'≥h+1 and K'<a'+h−1. In C^h⊗(C^a')* a generic K'-plane scalar kernel is achieved by M product probes via the product-span dominance lemma of [exact-rational §1](../exact-rational-conormal-interpolation/PROOF.md) on the full h-by-a' rectangle. To see that a good kernel exists, span K' products c_l⊗u_l with full-spark c_l and u_l nonzero on h consecutive cyclic remaining x_i labels starting at l and zero elsewhere. These linear forms exist since the omitted K'−h generic vectors are fewer than a'. For a conormal Σ_l c_l⊗u_l⊗w_l, evaluation at x_i followed by λ_i forces each active λ_i(w_l)=0 by independence of the h active c_l. Thus every w_l vanishes, also proving product independence. Goodness is open. All such specialized certificates prove nonempty rank opens on generic common factors. Remove the h-groups, leaving d<h unmarked columns.

## 2. Primary and secondary tests

Use floor(M/h) individual primary probes on each remaining unmarked column; its scalar residual demand is R=M mod h. For the K marked columns use primary counts q_j differing by at most one with total

    Q = ceil((KN+dR)/h).

Each marked probe with primary column j has one optional secondary column l≠j. With common generic x it tests G_j(x)+ε G_l(x). Its limiting equations after one row division are G_j(x)=0 in H_j and λ_j G_l(x)=0: apply λ_j divided by ε and then set ε=0. Without a secondary take only the H_j equations. It suffices that the limit kills all columns. Marked j needs m_j=N−(h−1)q_j scalar secondary probes. Add an unconstrained dummy demand hQ−KN−dR for unused secondaries.

For marked target j put n=K−1, D=a−1−q_j, H'=H_j. For an unmarked target put n=K, D=a−floor(M/h), H'=H. After the primary constraints the map factors through a D-dimensional domain (quotient by the primary probe vectors and also x_j for a marked target). The remaining equations on F:C^D→H' are n original forms λ_i F u_i plus the secondary λ_p F u' coming from primary columns p, with i≠j for a marked target. All their argument vectors are independently generic for this fixed target: the n other original vectors and the distinct secondary probe vectors are free relative to the defining quotient. The total is D·dim H' equations. They are independent if each λ_i occurs at most D times: place the occurrences consecutively by label into cyclic bins 1,...,D, giving dim H' distinct labels per bin; specialize corresponding vectors to those basis vectors. Full spark holds on H_j for labels other than j. These nonempty opens intersect for all targets despite using the same x in both parts of each probe.

## 3. Integer schedule

Each marked primary row p supplies q_p secondary slots, forbidden only at its own column. Per edge use capacity D−1 at target columns, allowing for the original occurrence; dummy capacity is unrestricted. The demands sum to Q. We exhibit a fractional transportation, hence an integral one by integral flow.

Write q_0=floor(N/h)≥2(h−1). Since N/(h−1)−N/h≥2 and dR/(hK)<1 (K>2h follows from N≤a(h−2)−h+1), q_0≤q_j≤floor(N/(h−1)), so m_j≥0. Capacities D−1 are ≥2 on marked targets since ceil((K−1)/(h−1))≥3, and ≥1 on unmarked ones since D=ceil(K/h).

Initially distribute each marked demand m_j uniformly over the K−1 allowed rows; all other demands uniformly over K rows. The largest initial entry b_0 is ≤max((q_0+h−1)/(K−1),(h−1)/K)<3/2 since q_0≤a−2, K≥a+1, K>2h. Every unmarked or dummy entry is <1/2. With q̄=Q/K, the load at p is

    q̄+(h−1)(q_p−q̄)/(K−1).

Its distance from q_p is <1. Transfer excess from low-q rows to high-q rows in any amounts balancing those discrepancies. For each such pair transfer proportionally over their common allowed targets, where initial entries coincide; their common mass is at least q_0−b_0. Thus each entry changes by at most its initial value divided by q_0−b_0. For h≥4 this multiplies entries by <4/3 as q_0≥6. For h=3, b_0≤1 since q_0≤a−2≤K−3, and q_0≥4, again giving multiplier ≤4/3. All capacities are respected and entries nonnegative. This proves the schedule. Its cost for the remaining columns is Q+d floor(M/h)=ceil((KN+dM)/h), as claimed.

## 4. Application to P8

If h divides c and E/L≤K/h≤r/c, assemble c/h disjoint h-blocks with K full tangents each; remaining labels furnish the genuine arms. The count holds by the first inequality. The usual simultaneous open and integer-grid interpolation give the exact H3 witness. This is not a universal allocation claim.
