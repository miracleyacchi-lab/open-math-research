# Actual one-axis owner terminals and all C=1 perfect mixed seeds

This is an exact mathematical supplement to AOP-Certificate-Perfect-Mixed-Cell-ZeroOwner-Peeling-Finite-Reduction.md. It closes two precise remaining seed classes. No general C>1 mixed rank or new pure AOP novelty is claimed.

## 1. One-axis terminal (arbitrary core)

Use the perfect mixed-state notation: M=dim W, w=sum projective dimensions of its physical factors, C=w−1; K own full points, external B fibers α_B, external A fibers α_A, inclusive R_B=α_B+K, R_A=α_A+K, exact equality R_B m+R_A n+KC=Mnm. Suppose A dimension n=1, B dimension m≥K, and
    R_B ≤ M−w
(equivalently H_B=(M−1)−R_B≥C). This condition is sufficient for full genuine mixed rank.

When A is one-dimensional, the old B-direction labels are R_B actual pure W vectors, including the K owner W vectors. Let L be their radial span in W. The old span L⊗B has rank R_B m if the pure vectors are independent. For each given owner w_i, its actual cone tangent T_W(w_i) in W has dimension w+1 and contains w_i. The projection of every other pure W label modulo this tangent spans W/T_W(w_i), because standard pure coordinates span W. Since R_B−1≤M−w−1, they can be chosen with independent projections. This gives one nonempty rank-open on the actual W parameters for that owner: L is independent and L∩T_W(w_i)=C w_i. Do this as an open condition for each of the K owners; the finitely many nonempty opens intersect in the irreducible pure-label parameter space, so all properties hold simultaneously. Therefore each owner residual W tangent projects to exactly w independent dimensions in W/L.

Choose the K actual owner B labels to be distinct coordinate basis vectors of B, possible because m≥K. Their residual W tangents are then independent in the corresponding disjoint B slots, giving rank K w. The external A-direction fibers are now just α_A true simple W×B vectors (A dimension one). Their projected pure vectors span (W/L)⊗B; therefore they may be chosen one by one to complete the rank modulo the owner residual W tangents. The number required is exactly
   (M−R_B)m−K w = α_A,
by the perfect equality (R_A=α_A+K and C+1=w). The choices are actual and independent of the arbitrary unused owner B labels; full rank is a nonempty rank-open on all physical factors. This proves the terminal. The direction-swapped statement is identical.

The lower condition m≥K is explicit: nothing here infers the joint W tangent rank if the owner B labels cannot be chosen independent. The preceding necessary per-owner gate H_B≥C remains necessary in a perfect cell.

## 2. Complete C=1 perfect mixed theorem

Assume C=1 and W is a physical product with M≥3. Then, up to trivial one-dimensional factors, W is either one dimension-3 factor (M=3), or two dimension-2 factors (M=4), because w=C+1=2. Use the literal mixed state for a divisor K|M, g=M/K, inclusive counts R_B=KP,R_A=KQ with P,Q≥1, and
    g n m=P m+Q n+1,
    1≤KP/n≤M−1,   1≤KQ/m≤M−1.
Every such state has full rank. This includes all its finite seed cases without numerical computation.

First, gcd(Q,m)=gcd(P,n)=1 follows on reducing the exact equality modulo m and n respectively; also gcd(n,m)=1. If n=m, then n=m=1. That case has g=P+Q+1≥3; with M=3 or4 and K|M this forces K=1. Its own actual W tangent rank is w+1=3; the external direction fibers in the two 1D physical axes are simply pure W vectors, in count P+Q−2=M−3. They span the quotient generically, giving full rank.

Suppose n>m. The earlier zero-owner peel uses n0=m/gcd(Q,m)=m, n1=n−m. Its residual inclusive B count is KP' where
   P' = ((g m−Q)(n−m)−1)/m.
This is integer; g m−Q≥1 by density, n−m≥1, hence P'≥0. If P'>0, the peel is valid with all required gates (including when m≤K). To see lower density, put u=M−R_A/m. The original density yields u>1 since R_B/n=u−K/(mn)≥1. As u−1 has positive integer numerator over m, u−1≥1/m. Thus for n1≥K,
   R_B1−n1=(u−1)n1−K/m≥0.
For n1<K, the positive multiple R_B1=KP'≥K>n1 also gives it. Upper density is immediate from u≤M−1, R_A unchanged. The earlier projected packet theorem supplies the discarded directional-only cell with lesser density, its common actual open proof applies unchanged, and the residual perfect mixed state has strictly smaller sum of widths. This is a valid recursion. When m>n use the symmetric peel.

It remains if P'=0 in the n>m orientation (or its transpose). Then positive integers satisfy (g m−Q)(n−m)=1, so exactly
   n=m+1,  P=1,  Q=g m−1.
The original density KP/n=K/n≥1 forces n≤K, and Q≥1. These facts yield the following complete list, using only the divisors of M=3,4:
- M=3: K=3,g=1,n=3,m=2,P=1,Q=1.
- M=4: K=2,g=2,n=2,m=1,P=1,Q=1.
- M=4: K=4,g=1,n=3,m=2,P=1,Q=1.
- M=4: K=4,g=1,n=4,m=3,P=1,Q=2.
There is no K=1 hard case, n≥2. For M=3 K=3 or M=4 K=4 with m=1, Q=0 is excluded, and the listed m exhaust n≤K. Their transposes are equivalent.

## 3. Actual nondefective witnesses for the four hard classes

For the listed hard classes with n dividing K (the first, second, and fourth), in fact n=K. Here α_B=K(P−1)=0; split A into n one-dimensional coordinate blocks and place exactly one own genuine pure point in each. In any A block the local base is Y=W×B, ambient M m. It contains one full tangent of Y (dimension w+m=m+2), and R_A−1 actual simple Y vectors, from the other owners' A-direction derivatives and the external A-fibers. Their count completes the exact ambient:
   R_A−1=KQ−1=K(gm−1)−1=M m−K−1
          =M m−(m+2), since K=n=m+1.
Thus the local actual own tangent can be completed by these simple vectors, since pure vectors span Y; choose them generically independent modulo the tangent. There is a nonempty rank-open for every slice. All same labels shared among slices can be chosen simultaneously because each slice's relevant pure-label parameters are freely accessible in the full product, and their finite nonempty open preimages intersect. Consequently the parent full mixed span splits as the direct sum of full local slices, proving these three classes.

The exceptional class is W=(2,2), K=4,n=3,m=2,P=Q=1, with no external fibers at all. Split B into two 1D coordinate blocks, placing two own pure points in each. In a B slice the base is Y=(2,2,3) in vector dimensions, ambient12. Take two true coordinate pure points differing in all three physical coordinates, for example (0,0,0) and (1,1,1). Their tangent supports are the Hamming one-step neighborhoods, disjoint because distance three; each cone tangent dimension5, giving rank10. The other two owners supply two true simple base vectors, which can span the 2-dimensional quotient by genericity (standard pure coordinates span). Each slice thus has a nonempty physical full-rank open; their common opens on the full parent point data intersect as above. This proves the final class. The transposes follow by exchanging A,B.

Induction on n+m using §2 and these exact bases proves all C=1 perfect mixed states with the specified inclusive-count and density hypotheses. Combined with the earlier perfect grid reduction this yields the corresponding balanced perfect pure format ranks for cores C³ or (2,2); those pure cases may be known by other methods. The proof does not claim nonperfect ranks, arbitrary C>1, m<K one-axis terminals, or Lean/publishing priority.
