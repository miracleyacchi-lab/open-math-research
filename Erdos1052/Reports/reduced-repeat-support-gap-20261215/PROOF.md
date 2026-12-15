# Reduced-denominator repeated-block support gaps
2026-12-15 JST. Continuation of shared-template-digit-width-20261215. Paper-level all-size necessary conditions for exact single-five odd-a H2. NEW: keep general integer coefficients instead of expanding smooth monomials; use primewise antichain LCM of REDUCED block denominators, eliminating dependence on nonrepeated word lengths and allowing even repeated word lengths where the reduced denominator is prime-to-3. The reflected subset-sum gap imposes a constraint on each individual repeated block, not just on total term count. No absolute X/a/e bound.

## 1. Exact context and notation
Use the assumptions/forest identities from the immediately preceding report (immutable commit 33cea2548a8cb62265772f9cd3c1b2ee9a8589a0): n=2^a 5^e prod p, a odd>=3, ordinary prime supply unique; each p=2^h 5^w prod children -1, h>=1,w>=0. Isolated binary root 3. X=sum binary w, Y=sum five h, 2^Y<5^X<2^(Y+1). Analyze either binary forest MINUS 3, or full five forest. Write b=2 or5, c=5 or2, respectively, n0=a or e, d=3 or2, H=total b-exponent, W=total c-exponent. The exact source root product R and product of multipliers D are
 binary: R=(2^a+1)/3, D=2^(a-Y-2)5^X, H=a-Y-2, W=X;
 five: R=(5^e+1)/2, D=5^(e-X)2^Y, H=e-X, W=Y.
In particular D<b^n0 and H<n0. These are inherited exact identities, not approximations.

Choose core vertices containing all leaves and genuine branches, optionally others. Each core has one upward stretch of noncore unary rows; partition stretches into arbitrary consecutive blocks, possibly empty. Mark certain blocks as repeated: each is k>=2 copies of a word m_1,...,m_t, m_j positive even 2,5-smooth. Every other unary row is nonrepeated (may be grouped into arbitrary contiguous nonrepeated affine words). Unlike preceding report, NO odd-length restriction is needed if the reduced denominators below meet the stated condition.

For repeat block j:
 M_j=prod m_i, V_j=sum_(i=1..t) prod_(l>i) m_l;
 A_j=V_j/gcd(V_j,M_j-1), B_j=(M_j-1)/gcd(V_j,M_j-1).
The actual transform is p=M_j^k q - (A_j/B_j)(M_j^k-1).
Because all m_i>=2,
 0<V_j<=M_j-1, so 0<A_j/B_j<=1.
Indeed V_j=1+m_t+... and M_j-V_j>=1 follows inductively (or by summing (m_i-1) prod suffix). The same V<=M-1 holds for nonrepeated words of ANY length.

Give every repeated block its OWN formal variable Z_j. Substitute the affine map
  q -> Z_j q - (A_j/B_j)(Z_j-1).
All other rows stay as actual affine/product-minus-one maps. Let P(Z) be the product of formal root polynomials. It is multiaffine, since different blocks label disjoint rows and are represented by distinct variables even if their M_j coincide. Evaluating Z_j=M_j^k recovers R exactly. Let
 H_j=v_b(M_j^k), W_j=v_c(M_j^k), r=#marked repeated blocks,
 H0=H-sum H_j, W0=W-sum W_j,
 D0=b^H0 c^W0 (product of all unmarked-row multipliers).
Let r_v be the number of marked blocks in the stretch above core v, and C=#cores. Define
 Q=prod_v(2+r_v).

## 2. Exact reduced-denominator clearing and weighted L1 norm
A correction selection at any core or block eliminates descendants. Hence in a single expanded monomial the denominator factors B_j from selected repeated corrections lie on an antichain. Define G to be the LCM of products of B_j over ALL antichains (include empty product1). Equivalently, recursively take product for disjoint subtrees/forest roots, and lcm(B_j, G_child) at a repeated block, unchanged at nonrepeat. This works primewise: maxima of valuation sums add across disjoint branches. Thus GP has integer coefficients, G divides prod B_j, and
 G<=prod B_j<=prod M_j<=sqrt(D/D0).
The preceding shared-exact-product denominator is an upper bound: B_j divides M_j-1, and multiplicities of any M_j selected simultaneously are bounded by its antichain width. Our G can be strictly smaller, and cancellation V_j/gcd permits even-length templates when appropriate.

BINARY admissibility: require 3 not dividing G, equivalently 3 not dividing EACH B_j. This permits all odd t (M_j=-1 mod3 by odd-a row parity), but also many even t; for example m=(2,8), M=16,V=9,B=5. The local prime path 811,1621,12967,25933,207463 realizes two repeats; this is NOT claimed to be an entire admissible H2 forest or solution. Not every even word is eligible: m=(2,32), M=64,V=33,B=21.
FIVE: G odd automatically since every M_j is even. No restriction on t.
Use only admissible marked blocks on binary side; unmarked rows always unrestricted.

For a rational polynomial let ||P||_1 be sum of absolute coefficients after combining monomials. We prove
                         ||GP||_1 <= G D0 Q.                 (1)
For a subtree normalized by its product U0 of all unmarked multipliers, let L=||P_sub||_1/U0. At its core, with multiplier m>=2 and subordinate subtrees of normalized norms L_i, the triangle/product inequality gives L<=prod L_i+1/U0. Now process its upward stretch:
  nonrepeat affine word M*q-V: U0 becomes M U0, and L increases by at most V/(M U0)<=1/U0-1/(M U0);
  repeated block: U0 stays unchanged and L increases by at most 2(A_j/B_j)/U0<=2/U0.
The nonrepeat increments telescope over the stretch even if interrupted by repeated blocks, to at most 1/U_init where U_init is the unmarked product at the core before the stretch. Total repeated increments <=2r_v/U_init. Hence L_top<=prod L_i+(2+2r_v)/U_init<=prod L_i+1+r_v because U_init>=2. Bound the L_i inductively by Q_i>=1; then L_top<=(2+r_v)prod Q_i. Multiply across roots. This proves (1). In particular no unmarked-word lengths, no t_j or k_j occur in Q; only marked block counts on each stretch.

Writing P(Z) with multiaffine coefficients and evaluating, we get
 GR=sum_(I subset {1,..,r}) alpha_I b^(sum_{j in I} H_j) c^(sum_{j in I} W_j)
 where alpha_I integers and sum |alpha_I|<=G D0 Q. Zero coefficients may be omitted. On absorbing the c powers into the integer coefficients beta_I,
 GR=sum_I beta_I b^(sum_{j in I} H_j),
 sum |beta_I| <= G b^H0 c^W Q =: K.                        (2)
Note K>=G. The actual low-cut coefficient mass can be used instead of this conservative total bound.

## 3. Source-residue gap, reflected subset sums
General arithmetic fact: if d>=2, gcd(d,b)=1, d does NOT divide G, R=(b^n+1)/d is integral, and 1<=i<=n with b^i>=2G, then
 dist(GR, b^i Z) >= (b^i-G)/d >= b^i/(2d).                (3)
Indeed the residue r_i of GR in [0,b^i) satisfies d*r_i=G+ell*b^i, with ell in {1,...,d-1}: ell=0 would imply d|G and ell<0 or ell>=d impossible because 0<G<b^i. The distances to 0 and b^i have the indicated lower bound. This proves also the local inequality for any signed expansion GR=sum eps_j b^u_j c^v_j:
 sum_(u_j<i) b^u_j c^v_j >= b^i/(2d);
 in particular some u_j in [i-Vmax log_b c-log_b(2dN),i-1].
This does not depend on a digit convention. For the actual sources d=3 and2 our denominator admissibility ensures (3).

Sort H_j nondecreasing. Include zero H_j (possible five-own w=0) without harm. Put S_j=sum_(l<j) H_l and T=sum H_j. WE PROVE
              H_j <= S_j + log_b(2d K) for every j.         (4)
If H_j<=S_j it is trivial. Otherwise every subset sum of the H_l's is <=S_j or >=H_j (either it uses only earlier terms or it includes a later term). Reflect by complement: every subset sum is <=T-H_j or >=T-S_j. Assume H_j>S_j+log_b(2dK) to get a contradiction. The integer cut i=T-S_j satisfies H_j<=i<=T<=H<n0 and b^i>2dK>=2G. In (2), all terms with exponents >=i vanish mod b^i, while every remaining term has exponent <=T-H_j. Their absolute total is <=K b^(T-H_j)<b^i/(2d), contrary to (3). This proves (4), including arbitrary repeated lengths, zero heights, and arbitrary placement/branching of all unmarked rows.

Explicitly the uniform slack in (4) is
 C_gap=H0 + W log_b c + log_b(2d G Q).
So sorted repeat heights form a sequence with no superincreasing gap exceeding this slack. In particular T<= (2^r-1) C_gap (induct on partial sums), but (4) is stronger locally: this global inequality alone does not imply (4). Unlike the prior total signed-term bound, the local cut rules out a cluster of too-large repeat heights even if there are very many signed terms elsewhere. This does not establish that actual all-size forests have uniformly bounded C_gap or r.

A useful exact integer test for every j with H_j>S_j is b^(H_j-S_j)<=2d G D0 c^(W-W0) Q, directly from (4).

## 4. Single marked block, other rows completely arbitrary
Select ANY one repeated block of k>=2 copies of an admissible word; mark no other blocks. All other rows, no matter how numerous/varied, are unmarked. It follows that G=B_j, Q=3*2^(C-1) (one stretch has r_v=1, all others0). H0=H-H_j and log_b G<=log_b M_j=(H_j+W_j log_b c)/k. Therefore (4) gives
 (2-1/k) H_j <= H+(W+W_j/k) log_b c+log_b(2d*3*2^(C-1))
             < n0+(W_j/k) log_b c+log_b(2d*3*2^(C-1)).    (5)
Here H+W log_b c < n0 follows from exact D bound. In the binary pure case W_j=0, the bound simplifies to
  (2-1/k)H_j < a + log_2(18*2^(C-1)) - 1
using D<2^(a-1) for the binary forest minus3.
Choose cores exactly leaves and branches of the relevant forest, so C<=2L-R_count with L leaves, R_count roots. Thus every individual arbitrarily long repetition, even surrounded by completely irregular rows, is subject to (5); no bound on those other unary rows is needed.

Consequences: on a sequence of exact solutions with n0->infinity, k->infinity, C=o(n0), one has limsup H_j/n0<=1/2, since W_j log_b c<=W log_b c<n0. This applies for UNBOUNDED X, not just fixed X. At fixed binary X and bounded leaves one can sharpen (5) with H=a-Y-2 and W=X exactly; no such boundedness is posited in the original problem. Five side additionally C<=Y because h>=1 on every row; if e/X->infinity, then C=o(e) automatically. Hence any five-side repeat with k->infinity on such an escape has limsup H_j/e<=1/2 without a leaf cap. This does NOT exclude multiple large blocks or dense irregular unary words.

## 5. Scope
New paper result: reduced denominator with primewise LCM, integer multiaffine coefficients and norm independent of unmarked word lengths, local reflected subset-sum obstruction; single-block bound (5). It is a necessary restriction, NOT an absolute upper bound on a,e,X. No claim to show the actual required complexity or leaf count bounded. The general unbounded-X and prime-index branches remain OPEN. No Lean kernel/official submission. Synthetic exact checks independently inspect denominators, coefficients, subset support, local residues and gap inequalities. Actual two byte-identical runs: 1000 synthetic forests, 8184 combined rational coefficients, 8262 explicit antichain products, 264 strict reduced LCM cases, 5000 even-word eligibility controls, 108257 source-residue cuts, 4400 implanted source profiles with 19504 reflected-gap and 187492 local-mass checks, and one local even-word prime path. These are not a search for UPNs or a replacement for the universal proof.

Project sources:
- Previous exact H2 shared-template proof (immutable) https://github.com/miracleyacchi-lab/open-math-research/blob/33cea2548a8cb62265772f9cd3c1b2ee9a8589a0/Erdos1052/Reports/shared-template-digit-width-20261215/PROOF.md
- Prior carry-gap framework, different polynomial coefficient/carry approach: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/joint-carry-width-20261205
- Prior fixed-e periodic multiaffine/cone approach (related, not the present reflected support gap): https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/fixed-e-periodic-valuation-cone-20261208
- Earlier periodic and congruent affine-block covers (periodic length/prime reuse): https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/modular-segment-cover-20261208
- Shared ledger read at start, blob 128256b6a9ccc3b8a934263460a4e8859e02303e. Targeted overlap review, not exhaustive archive reproof/priority audit.
