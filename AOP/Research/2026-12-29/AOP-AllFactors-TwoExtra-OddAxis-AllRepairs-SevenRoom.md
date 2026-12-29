# Constant-room improvement for all three true two-extra nonscalar repairs: seven instead of one hundred

Status: independent audit requested. This strengthens only the size/count gates of the independently audited AOP-AllFactors-TwoExtra-OddAxis-Nonscalar-AllRepairs-LargeRoom theorem. Its actual radial/skew formulas, uniform incidence logic and scaling back to the genuine rank minor are unchanged. Leading rank still has to be provided by an independently accepted theorem.

## 1. Reduce correlated auxiliary parameter count

Use odd chosen axis c=2b+1, b≥2, q=M−γ−t(L+c)−2, r=q+2, R=cq−2L≥0, k=L−br≥0. Keep h≤min(L/(4c),L/12), L≥max(4c²+4c,300), M≥(L+c)^5,t≥e3, br≤L. The actual combined first jets B_i:V→C^{br} of each b active slices are surj. Instead of counting arbitrary K_i, independent projector matrices and right inverse matrices separately, parametrize just these two full B_i matrices, each of dimension brL. Choose on each nonzero maximal-pivot chart the canonical rational right inverse, solving on the selected br coordinates and zero on the others. This determines K_i, the sectional pieces s_{ia}, and projections P_{ia}=s_{ia}B_{ia} rationally. There are finitely many charts, and all star leading spaces and corrected column formulas use exactly these valid choices. (Another section differs by K_i-valued correction, which is in the already retained polar columns; no independence from actual correlated B_i is assumed.)

For the two groups' true quadratic coefficient tuples H_{ia}, allow completely arbitrary b r-tuples of mixed quadrics per group. Therefore the total correlated auxiliary dimension bound is now
A=2brL+2br H2dim ≤ 2L²+L³,
using br≤L and H2dim≤L²/2. This counts all actual aux parameters, even if correlated arbitrarily with Q,C. It is valid in the uniform fiber incidence of the previously audited repair theorem, since those proof arguments already permit arbitrary B,H with the actual admissibility opens. Rational chart expressions can have denominators cleared on their nonzero chart and are constructible.

## 2. Test every mixed cubic derivative monomial with shared half-pair velocity sets

The scalar space of mixed cubics has basis monomials x_i x_j x_k on coordinate slots from three distinct original blocks. Split the L coordinate slots (not necessarily whole original blocks) into two halves of sizes floor(L/2),ceil(L/2). For each unordered pair of coordinate slots a,b in the same half but distinct original blocks use one test v_{ab}=e_a+e_b. For each coordinate slot d use w_d=e_d. Every distinct-original-block triple has some pair in the same half; choose once and for all such a pair a,b and remaining coordinate d. Then the scalar functional dC_{v_{ab}}(w_d) extracts exactly its coefficient at these sparse values, since v has only those two nonzero slots, the derivative slot d is distinct, and mixed cubics use distinct blocks. Thus the chosen H3dim derivative functionals are exactly the basis coefficient functionals at this specialization, so they remain jointly independent for a generic perturbation of the entire shared tuple of test velocities. On this open all test pair rank conditions required in the uniform incidence argument can hold simultaneously: for any fixed admissible actual aux with generic E and radial ranks, each test pair's good condition pulls back to a nonempty open under its own product-coordinate projection from the test tuple space. A finite intersection with the derivative-surjective open is nonempty.

Number N of v test slots is at most binom(floor(L/2),2)+binom(ceil(L/2),2) ≤ L²/4−L/2+1/4. Number of w test slots is L; therefore the independent auxiliary constants C(v_{ab}),C(w_d) needed to determine the two actual radial vectors at all chosen pairs cost at most (N+L)r ≤ (L²/4+L/2+1/4)r. We may treat these constants as completely arbitrary, ignoring their correlations with the derivative evaluations, as in the earlier proof. No overcount by number of test pairs.

For oriented skew J at the chosen H3dim pairs, the actual base rank m+2=r−R−1 holds on the simultaneous good open after both true radials are independent. Each membership of J in that fixed base plane costs R+1 independent linear coefficient conditions in C, since the derivative evaluations are jointly independent over all H3dim chosen pairs. Thus the earlier uniform incidence and generic-fiber projection argument works under
(R+1) H3dim > A+(N+L)r.       (Skew')
All quantifiers are unchanged: fixed generic Q, arbitrary admissible correlated B,H, arbitrary permitted independent constant value vectors, and for every chosen derivative-surjective test tuple in its open the bad cubic coefficient incidence has codim positive if this integer inequality holds. Generic actual Q,C avoids all such bad data. The preceding two radial repairs need just
(R+2) H3dim > A+L+r,         (Rad')
using H3dim independent evaluation vectors as previously. The same actual ε normalization, and final w→ηw scaling of the oriented skew, then produce the genuine full rank minor.

## 3. Arithmetic: R≥7 suffices for b≥2

From h≤L/(4c) and c≥5, h≤L/20. The usual exact mixed monomial count gives H3dim=(L³−3LΣ n_i²+2Σ n_i³)/6 ≥17L³/120. Also r≤L/b≤L/2. Therefore
A+(N+L)r ≤ L³+2L²+(L²/4+L/2+1/4)(L/2)
= (9/8)L³+(9/4)L²+L/8.
At L≥300, this divided by L³ is ≤9/8+9/1200+1/(8*300²)=1.1325014..., strictly less than 8*(17/120)=17/15=1.133333....
The same comparison by exact fractions is 9/8+3/400+1/720000 <17/15. Hence Skew' holds when R≥7. Rad' also holds: A+L+r≤L³+2L²+3L/2, whose L³ coefficient at L≥300 is≤1+1/150+1/60000<9*17/120. Thus under R≥7 both real radial/skew repair gates are satisfied.

Consequently, with the previously independently audited leading rank proof, sufficient full lower rank is R≥max(7,4b−3). With the newly proposed and independently auditable OneVelocityProjection leading improvement, it is R≥max(7,2b−4). At c=5 this reduces the open lower primitive room range to R=0,...,6; at c=7 the same; for larger b the leading threshold may dominate. The b=1 full small-room theorem is already known separately. No claim that the remaining small rooms or upper ranks are closed.