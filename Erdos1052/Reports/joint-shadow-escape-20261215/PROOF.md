# Source shadow congruence and exterior path-sensitive escape
2026-12-15 JST. Continuation of joint-zero-transport (73a044d8348d421b020efac822653f75e5d878e6). New single-zero (not two-zero) necessary constraints, for arbitrary external branching and open counts: replace each open top by its affine fixed point, use parity of the five-source product after fixed 313 removal to prevent exact low-term cancellation, amplify congruence by the entire exterior path above each open top, bound virtual shadow magnitude with a constant factor per open block rather than per exterior row. Also an unconditional binary alternative and a modal-exterior shadow escape criterion. Not absolute X,a,e bound.

## 1. Setting
Same actual assigned odd-a single-five H2, e=4 mod8, isolated binary 3 and protected 313->157->79 five component removed. Actual source-root products R_2=(2^a+1)/3, R_5=(5^e+1)/626. All remaining primes >=7, distinct and outside 2,5,3,313; p+1=m_p prod child, m_p=2^h5^w with h>=1,w>=0. Select any grouped joint zero f*=640/939 for the cutoff B=2^X. After completing all open blocks, actual cut roots are non-open roots of product A_i in color i=2,5, and distinct open tops p_j=(C_j M_j^k_j+U_j)/G_j, with 0<U_j<=G_j, G_j odd, C_j>0, k_j>=2, theta_j=U_j/G_j. Write O_i open set, r_i=|O_i|, A=A_2 A_5, G_i^tot=prod_{j in O_i}G_j, Gtot=G_2^tot G_5^tot. The joint-zero equation gives 939 A | Gtot. Also G_j<M_j; U_j odd since V_j=1+sum even suffix products and gcd(V_j,M_j-1) odd. Outside cut, let D_out,i=2^H_out,i 5^W_out,i be the product of all actual omitted row multipliers of that color. For j in O_i let Hpath_j,Wpath_j be sums of h,w over the STRICT ancestors of p_j up to its actual true source root; all these ancestors are exterior because p_j is a cut root. Paths can merge, no disjointness assumption. If p_j is a true root, both path weights zero. Write H_j=v2(M_j), W_j=v5(M_j).

## 2. Constant shadow and path-amplified congruence
Collapse the cut: non-open root s retains its actual label s, every open top p_j is now replaced by theta_j in a new evaluation (called constant shadow). All actual exterior rows are evaluated with unchanged m_p using x_v=m_p prod child x-1, including newly appearing true leaves. Actual root products of the exterior-expanded forests become signed rational products Z_i. The product for a color with no open equals the actual root product of that color. Unique supply means each shadow input occurs exactly once in the multiplication-recursion, so denominators at disjoint branches divide disjoint products of G_j. Thus G_i^tot Z_i is an integer. Moreover all reduced numerators and denominators are odd (terminal theta and other roots have this property; row multiplier even implies subtracting 1 preserves it); Z_i never zero. This remains true with any branching, or negative shadow values.

For b=2 or5, telescope R_b-Z_b by replacing p_j by theta_j one input at a time in any order. In the individual difference at j the derivative along its unique ancestor path is the product of its exterior ancestor multipliers times the values of the disjoint sibling subtrees and other full roots, evaluated with actual or shadow inputs. Their total denominator divides prod_{l!=j} G_l: no repeated input, j absent. The difference in the j input is C_j M_j^k_j/G_j. Therefore
 v2(G_2^tot (R_2-Z_2)) >= min_{j in O_2}(k_j H_j+v2(C_j)+Hpath_j),
 v5(G_5^tot (R_5-Z_5)) >= min_{j in O_5}(k_j W_j+v5(C_j)+Wpath_j).
If difference is zero interpret valuation +infty. Empty minima +infty. In fact same statement for both valuations of either source difference, but own-base valuations needed now. Define
 d2=min(a, min_{j in O_2}(k_j H_j+v2 C_j+Hpath_j)),
 d5=min(e+v5(G_5^tot), min_{j in O_5}(k_j W_j+v5 C_j+Wpath_j)).
Subtract source leading term (3 R_2=2^a+1, 626 R_5=5^e+1) to obtain exact congruences
 2^d2 | 3G_2^tot Z_2-G_2^tot,
 5^d5 | 626G_5^tot Z_5-G_5^tot.                           (S)
The second integer is odd (626 even, G_5^tot odd), so is nonzero ALWAYS. Thus
 5^d5 <= |626G_5^tot Z_5-G_5^tot| <=G_5^tot(626|Z_5|+1).
This directly treats any single/sole joint zero, even if no further zero occurs. The first integer is nonzero unless Z_2=1/3; in particular always nonzero if 3 does NOT divide G_2^tot, by reduction mod3. No general nonvanishing on binary if 3 divides G_2^tot claimed. Nonzero binary gives 2^d2<=G_2^tot(3|Z_2|+1).

## 3. Uniform exterior magnitude bound for arbitrary branching
For each color use an envelope L_v>=max(1,|x_v|) for the constant-shadow values x_v: at open input L=1, at other cut root s L=s. Exterior rows are *affected* if at least one open input is a descendant; for unaffected rows set L=m_p prod L_child, which bounds max(1,|x_v|) since x_v is the unchanged positive actual prime. For affected rows set L=m_p prod L_child+1, which bounds by the triangle inequality (no sign restriction). All L>=1, at an exterior row L_v>=2 L_child for every child. The product of envelopes at full roots equals exactly
 A_i D_out,i prod_{v affected} [1+1/(m_v prod L_child)].
Cover affected rows and open inputs by disjoint paths, choosing one affected child at every affected row. Each path starts at a distinct open input (every affected row has an affected child, and unique supply makes selected parent unique), at most r_i paths including zero-length paths. At the l-th affected row (l>=1) along its selected path, L_child>=2^(l-1), hence its factor <=1+2^-l. The product along ANY finite such path is <5/2: first two factors <=15/8, product beyond two <=1/(1-sum_{l>=3}2^-l)=4/3, strictly smaller for a finite path. Product inequality follows from prod(1+t)<=1/(1-sum t) for nonnegative t with sum<1. Consequently
 |Z_i| <= A_i D_out,i (5/2)^r_i                          (E)
(with strict inequality for r_i>0). Arbitrary exterior leaves/branching and number of rows allowed; factor per OPEN input not per row; no dependence on large actual q_j or p_j except the non-open root product.
 
Since A_i G_i^tot <= A Gtot <= Gtot^2/939 and 627/939<1, (S),(E) imply the FIVE bound
 5^(d5-W_out,5) < Gtot^2 (5/2)^r5 2^H_out,5.              (T5)
Here 626|Z|+1 <=627 A_i D_out,i (5/2)^r_i, and this holds also r_i=0. If no five open, d5=e; (T5) may be weak, not claimed contradiction.
Likewise BINARY, unless Z_2=1/3:
 2^(d2-H_out,2) < Gtot^2 (5/2)^r2 5^W_out,2,              (T2)
using 4/939<1. This is unconditional on the binary side if 3 does not divide G_2^tot. These are all-size single-zero inequalities at arbitrary r. Use Gtot<prod M if desired to remove denominators from RHS.

## 4. Charge outside the ancestor path, not the entire exterior
Let K5=2 ln Gtot+r5 ln(5/2)+H_out,5 ln2, D5=K5/ln5. The exact total e=X+1+W_5^0+sum_{j in O5} k_j W_j+W_out,5. By (T5) either
 X+1+W_5^0+sum_{j in O5}k_j W_j+v5(G_5^tot)<D5
or some five open j satisfies
 k_j W_j+v5(C_j) < (W_out,5-Wpath_j)+D5.                (P5)
Thus an arbitrarily large exterior five-charge along the SAME path does not increase the permitted repeat budget in this second alternative. The relevant external five-charge is only that OFF this specific path. The first alternative also eliminates W_out,5. For r5>=1, put L5=min_{j in O5} k_j W_j, delta5=max_{j in O5}(W_out,5-Wpath_j)>=0. Both alternatives imply L5<delta5+D5 (in the first, X>=1, W_5^0>=0, sum kW>=L5). In particular if all five-charge in the exterior lies on every open top's ancestor path (possible when paths merge), then L5 < (2 ln Gtot+r5 ln(5/2)+H_out,5 ln2)/ln5, independent of total e or exterior charged path length. For a single five open this requires only that its ancestor path carries all outside five-charge.
 
Analogously, for r2>=1 and nonzero binary residual (or 3 prime-to G_2^tot), put D2=(2 ln Gtot+r2 ln(5/2)+W_out,2 ln5)/ln2. Then either Y+2+H_2^0+sum k_j H_j<D2 or some binary open satisfies k_j H_j+v2(C_j)<H_out,2-Hpath_j+D2. Hence min k_j H_j<max(H_out,2-Hpath_j)+D2. These are off-path budget tradeoffs, not absolute charge caps. H_out,5<=Y-6 and W_out,2<=X, so both can be made explicit in X, sigma=sum 1/k, Gtot<B^sigma. They do not bound sigma or the off-path budget unconditionally.

## 5. Modal exterior: forced signed shadow exit for any number of opens
Suppose all omitted rows are unary modal (m_p=2). Let g=prod_open(1+T_j)-1 from the joint-zero exterior identity, so every omitted label >1/g. If 2 A g<=1 then no non-open cut root s|A can be extended, because first omitted label 2s-1<2A<=1/g. There are no new leaves/branches. Every final root either is one of the original non-open cut roots or extends an open top along ell_j>=0 modal rows. For each five open j, its final shadow is z_j=1-2^ell_j(1-theta_j)<=1, hence Z_5=A_5 prod_{j in O5} z_j (signed). (S) gives
 prod_{j in O5}|z_j| >= (5^d5/G_5^tot-1)/(626 A_5).         (M)
If r5>=1 and 5^d5>Gtot^2, RHS>1 because Gtot>=939 A, Gtot>=G_5^tot, and 939 A_5-1>626 A_5. Therefore at least one five final shadow has z_j<-1. In particular if each five open satisfies 5^(k_j W_j)>Gtot^2, then 5^d5>Gtot^2 (e>=sum kW; v5 C and Wpath nonnegative), forcing this large negative exit. This is not a claim that the resulting actual prime is negative: shadow only the auxiliary constant evaluation. If some periods have W_j=0, the sufficient high-charge condition fails; cannot delete them without analyzing actual representation.

This modal criterion can be combined with a finite expansion independent of X beyond original periods. Let b0>=1 original block count, S0=sum_original ln M. Expand blocks with k<=4b0, or k ln M<=S0+ln b0. Every surviving open has sigma<1/4. Also T_j<=1/[(q_j-1)M_j^k_j] and g<=P sum T_j< (3/2)sum T_j<e^-S0/4, while A<e^S0/939. So 2Ag<1. If all exterior modal and no five opens, no five exterior (all five cut roots non-open); previous joint-cross-budget with r5=0,sigma<1/4 forces H_out,5>0, contradiction. Thus every remaining modal-exterior zero has some FIVE open. If additionally expand original five blocks with W_j>0 and k_j W_j ln5<=2S0, then all surviving FIVE opens with W_j>0 satisfy 5^(k_j W_j)>e^(2S0)>Gtot^2. Thus any modal-exterior zero in this expanded representation either has a five open with W_j=0 or has a five final auxiliary shadow <-1. Cost of all expansions bounded by max(1,4b0,ceil((S0+ln b0)/ln2),ceil(2S0/ln5)) times original K, since tested W_j>0. This is a restriction, not an exclusion of arbitrary modal exteriors. Negative shadows can occur with long exterior unary rows; general branching can do still more.

## 6. Scope and provenance
The new congruence uses the WHOLE exterior even beyond cutoff B, and applies if only ONE joint zero ever occurs. No claim of bounding arbitrarily large off-path charge, period widths, counts or negative-shadow growth. Still no unconditional absolute X,a,e bound, no full proof of H2, no Lean verification. Arithmetic synthetic checks verify polynomial telescoping/denominator/parity, path-envelope and valuation inequalities, not actual UPN existence.
- Actual grouped zeros and denominator: https://github.com/miracleyacchi-lab/open-math-research/tree/8974f33e4c15d186acf79a3a0a2c81417a7be6d8/Erdos1052/Reports/joint-zero-frontier-20261215
- Exterior return: https://github.com/miracleyacchi-lab/open-math-research/tree/d8cfcf09fb27f2a105938832bb2760e8757ddbfd/Erdos1052/Reports/joint-zero-return-20261215
- Cross-resource budget: https://github.com/miracleyacchi-lab/open-math-research/tree/16d7ef5a8e316ed4df37c0a96403522cc75d62e1/Erdos1052/Reports/joint-cross-budget-20261215
- Previous interzero transport: https://github.com/miracleyacchi-lab/open-math-research/tree/73a044d8348d421b020efac822653f75e5d878e6/Erdos1052/Reports/joint-zero-transport-20261215
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
