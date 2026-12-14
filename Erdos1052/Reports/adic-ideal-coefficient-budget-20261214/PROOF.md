# Five-source ideal coefficient budget via the p-adic Subspace Theorem (2026-12-14 JST)

M/C/O. Paper-level new asymptotic estimate, exact arithmetic regression, original H2 open. Targeted comparison with cumulative-charge-frontier-20261204 (especially M3, ancestor-closed ideals and active-width norm), joint-carry-width-20261205, leaf-path-contraction-20261214, charge-skeleton-branching-20261214 and astra-ultra-second-pass-20261214/FIVE_FOREST_FRONTIER_AREA.md. The underlying ideal expansion and the single-chain leading constant are NOT new. The new point is removal of both 2- and 5-parts of individual grouped ideal coefficients through a fixed-window Subspace Theorem, giving a smaller leading constant for every fixed positive width >=2 and a weighted estimate even with moving width. Public exact H2 and both R2 children read live; all hypotheses retained. No exhaustive independent reproof of archive or worldwide priority claim.

## 1. Exact definitions and claims

Exact single-five balance:
(2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1) 5^e prod_P p.
P consists of distinct ordinary primes outside 2 and 5. The ordinary supply forests F2,F5 exist by unique ordinary supplier. Define h_v=v2(v+1), w_v=v5(v+1), Y=sum_F5 h, X=v5(2^a+1)+sum_F2 w; Y=floor(X log2 5), W=sum_F5 w=e-X, X>=1. Let Vplus be the positive-w vertices in F5, K=|Vplus| (NOT the official R2 internal-exception K), Hplus=sum_Vplus h. Let ell be the width of Vplus under the ancestor order, equivalently terminal count of its ancestor-closed skeleton S. Let N be the number of ancestor-closed ideals in the induced positive-site poset, including empty. Write lambda=log2 5. For any nonempty ideal J let F(J) be its full ancestor closure in F5, d_J=sum_J w, H(A)=sum_A h.

Define c_J by the grouped forest polynomial constructed below. Let U_J=|c_J|/(2^v2(c_J) 5^v5(c_J)), positive integer.

THEOREM 1. Uniformly over arbitrary actual five-source forests, in the regime Y,K -> infinity,
    e lambda <= sum_(nonempty J) log2 U_J + o(Y N).
Moreover
    log2 U_J <= Y-Hplus-H(F(J)\J)+ell.
In particular
    e lambda <= (N-1)(Y-Hplus+ell)-sum_(nonempty J) H(F(J)\J)+o(Y N).
The small-o is uniform even when ell varies. More precisely, for every eta>0 there is a threshold on K (and hence implicitly Y>=K) such that the error is <=eta Y N. The threshold is ineffective.

THEOREM 2. For every fixed integer t>=1, on actual solutions with ell<=t, as X->infinity,
    e <= [lambda^t/(t+1)^(t+1) + o(1)] X^(t+1).
If also Hplus/Y -> 1, then e=o(X^(t+1)). More precisely with u=Hplus/Y,
    e lambda /Y^(t+1) <= (1-u)(u/t)^t + o(1).
In a sequence attaining the displayed leading constant for fixed t, necessarily K/Y->t/(t+1) and Hplus/K->1, so all but o(K) positive sites have h=1. Both e parities, the 8|e sibling, and arbitrary pure-side forests are included. These are relative upper estimates, not an absolute bound.

## 2. Grouped polynomial expansion

Introduce one independent variable z_v for every v in Vplus. For each ordinary vertex define recursively
    P_v(z)=2^h_v (z_v if w_v>0 else 1) prod_child P_c(z)-1,
and G(z)=2 prod_roots P_r(z)-1. At z_v=5^w_v, G=5^e because the ordinary root product of F5 is (5^e+1)/2. All P_v(0) are odd, hence nonzero (positive sites have constant -1). Every monomial is squarefree and its positive sites form an ideal J. Conversely every nonempty ideal J has a nonzero coefficient: to retain its marked sites the multiplication term at every vertex of F(J) is forced, and all boundary subtrees must contribute their constant. This gives exactly
    c_J = 2^(1+H(F(J))) prod_(q in boundary(F(J))) P_q(0).
Here the boundary consists of vertices outside F(J) whose parent is in F(J), or which are roots. There are no selected positive descendants of any such q. Thus v2(c_J)=1+H(F(J)), and c_empty=2 prod P_r(0)-1 is odd. We retain terms indexed by ideals even when their numerical degrees d_J coincide, without combining them. Evaluation yields
    c_empty+sum_(nonempty J) c_J 5^d_J = 5^e, 1<=d_J<=W<e.

## 3. Residual coefficient norm

For each boundary constant P_q(0), stop at the first positive vertex on each descent; its constant is -1. Pure subtrees, which have no positive vertex anywhere, evaluate to their actual label and cost at most 2^H(T) by exact cancellation p F(T)=2^H(T). Collapse all such subtrees into positive integer coefficients. Remaining zero-charge vertices form a truncated forest inside S whose leaves are incomparable in S; there are at most ell leaves. (Different boundary components are disjoint; each truncated leaf has a distinct terminal positive descendant.) Take the absolute majorant T_v=A_v prod T_c+1, where A_v=2^h_v times the collapsed pure-child product, A_v>=2; stopped positive children cost 1. The product of its root majorants divided by prod A_v is prod T_v/(T_v-1). Partition the truncated forest into leaf-starting disjoint paths; along a path from a virtual 1, T increases at least by x->2x+1. For length r, the product of ratios is at most prod_(i=1..r) [(2^(i+1)-1)/(2^(i+1)-2)] = (2^(r+1)-1)/2^r <2. Hence total loss <=2^ell. All remaining consumed h are on zero-charge vertices outside F(J); pure subtrees also have zero charge. Their h sum is at most Y-Hplus-H(F(J)\J). This proves the residual bound even BEFORE removing the 5-part. The same argument with empty F bounds |c_empty|<=2^(Y-Hplus+ell+1)+1. Also |c_J|<=2^(Y+ell+1) for each nonempty ideal. Since N<=2^K<=2^Y and ell<=K<=Y, the sum of absolute coefficients is <=2^(3Y+3).

## 4. Signed integer carries and uniform fixed-window theorem

Order the N-1 nonempty terms by nondecreasing d_j, set d_N=e and
    s_j=5^(-d_j)(c_empty+sum_(i<j)c_i 5^d_i), j=1..N.
All s_j are odd nonzero integers because the full sum is 5^e and all subsequent terms have degree >=d_j. s_N=1. They satisfy
    5^(d_(j+1)-d_j) s_(j+1)=s_j+c_j.
Uniformly |s_j|<=2^(3Y+3), (d_(j+1)-d_j)lambda<=3Y+4, and d_1 lambda<=log2|c_empty|=O(Y).

Fixed-window lemma: for each k>=1 and eps>0 there exists h0(k,eps) such that for any window [r,r+u), 1<=u<=k, all H(F(J_j))>=h0, one has
    (d_(r+u)-d_r)lambda <= log2|s_r| + sum_(j=r..r+u-1) log2 U_j + eps Y.

Proof by contradiction. Suppose violations with min H(F(J_j))->infinity; pass to fixed u. Put x_j=c_j 5^(d_j-d_r), so s_r+sum x_j=5^(d_(r+u)-d_r)s_(r+u). All coordinates have absolute value <=2^(C_k Y) for some fixed C_k, using the carry and gap bounds. Choose a rational subspace of minimal dimension containing infinitely many tuples (x_j) alone. Project isomorphically to a subset of coordinates indexed by A, |A|>=1. On the chosen subsequence sum x_j=sum_(j in A)b_j x_j for fixed rationals b_j. There cannot be a fixed nonzero rational linear relation on the projected x_j infinitely often, by minimality. Nor can a fixed relation including s_r with nonzero coefficient hold infinitely often: clear denominators, use s_r odd, all x_j divisible by 2^min H(F(J_j).

Apply Schlickewei's rational-coefficient p-adic Subspace Theorem to the vector (s_r,(x_j)_(j in A)), with coordinate forms at infinity and 2, and at 5 replace the s_r coordinate form by s_r+sum b_j x_j. Forms at each place are independent. The product of absolute values is at most
    |s_r| 5^(-(d_(r+u)-d_r)) prod_(j in A) U_j < 2^(-eps Y),
since the product of the absolute values of each x_j over infinity,2,5 equals U_j. If a primitive vector statement is used, divide by the common gcd: the product cannot increase, since the S-product of an integer is >=1, and the norm cannot increase. The norm bound implies the required negative power of the norm (with fixed exponent eps/C_k). The theorem forces a fixed nonzero rational relation on infinitely many vectors, contradicted above. This proves the uniform lemma, handling all x-only dependencies and signs. Sources: Schlickewei, JNT 9 (1977), 381-392, DOI 10.1016/0022-314X(77)90073-7; Evertse, The p-adic Subspace Theorem (2011), Theorem 1.1, r=n, https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf .

## 5. Uniform amortization across arbitrary width

Fix k and eps=1. Call an ideal small if H(F(J))<h0. It then contains fewer than h0 positive sites. Every site in such an ideal has positive-poset height <h0; each height level is an antichain of size <=ell. Thus the number of small ideals is at most sum_(i=0..h0) binom(h0 ell,i). Independently N>=2^ell (downward closures of subsets of a largest antichain are distinct) and N>=K+1 (prefixes of a linear extension). For fixed h0, the small-ideal fraction tends to zero UNIFORMLY as K->infinity: for large ell use the exponential lower bound 2^ell versus the fixed polynomial in ell; for bounded ell use K+1.

Split the sorted nonempty terms into consecutive windows of length k and possibly a shorter last window. Windows containing any small ideal have total gap cost O(kY * number of small ideals)=o(Y N) for fixed k. All other windows satisfy the fixed-window lemma; their total gap cost is at most sum log2 U_J + (4Y+3)(N/k+1). Add the initial O(Y) gap. Divide by Y N and let K->infinity, then k->infinity. This proves Theorem 1, with no fixed-width premise. If K stays bounded, the elementary gap bound gives e=O_K(Y).

## 6. Fixed-width optimization and near-extremal rigidity

For ell<=t fixed, partition positive sites into at most t chains (empty chains allowed). An ideal intersects each chain in a prefix; by AM-GM, N<=prod_(i<=t)(1+k_i)<=(1+K/t)^t. Theorem 1 and ell<=t imply
    e lambda <= (Y-Hplus)N+o(Y N)
    <= (Y-K)(1+K/t)^t+o(Y^(t+1)).
The bounded-K case is negligible. With x=K/Y, the maximum of (1-x)(x/t)^t for x in [0,1] occurs uniquely at t/(t+1) and equals 1/(t+1)^(t+1). Y=lambda X+O(1), proving Theorem 2. Keeping Hplus instead of K gives the more precise u inequality, since K<=Hplus. If Hplus/Y->1, the upper estimate is o(X^(t+1)). At asymptotic equality in the leading constant, uniqueness of the maximum forces K/Y->t/(t+1); the nonnegative loss (Hplus-K)(K/t)^t is then o(Y^(t+1)), hence Hplus-K=o(K). Since each positive site has h>=1, at most o(K) sites have h>=2.

Comparison with Dec4 old elementary bound e<=X+[(1+K/t)^t-1](X+O_t(1)) gives leading coefficient lambda^t/t^t; new coefficient lambda^t/(t+1)^(t+1). t=1,2,3,4 old 2.32192809,1.34783752,.46364175,.11354162; new .58048202,.19967963,.04889972,.00930133. The t=1 constant also follows from previous five-frontier-area work, not counted as new. Width 2 and higher and arbitrary-width weighted ideal estimate are the actual extensions.

## 7. Verification and limitations

Local exact Python regression executed twice with byte-identical output:
{'abstract_forests': 1200, 'actual_carries': 1, 'actual_five_source_forests': 1, 'actual_ideal_coefficients': 1, 'control_carries': 0, 'exact_source_controls': 2, 'nonempty_ideal_coefficients': 14766}
PASS: exact coefficient identities and arithmetic bounds; not a test of the Subspace Theorem.
The actual fifth UPN five-source chain 313->157->79 has h=(1,1,4), w=(0,0,1), e=4. Exact controls 3 and 13->7. Abstract synthetic labels may be composite or repeated; no hypothetical H2 witness is claimed. The script checks ideal support independently, exact coefficient formula, 2-adic valuation, residual bound, evaluation and known exact carries. No numerical threshold for Subspace Theorem and no Lean/kernel/axiom/official submission. Both branches R1 and both R2 children remain open. This controls e relative to X and width, but gives neither universal X/width bound nor absolute a. Fixed-e binary escape remains unresolved. Current proof and arithmetic are independently inspectable; no claimed exhaustive archive/literature priority.
