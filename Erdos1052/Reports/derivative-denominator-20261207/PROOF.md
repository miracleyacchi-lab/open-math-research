# Charged-root denominator detection (2026-12-07)

Status: new paper-level lemmas and an exact reformulation of the assigned H2; no uniform bound, H2 solution, or Lean verification. The original problem and literal target are unchanged. All statements about a genuine forest require distinct ordinary prime labels (outside 2,5), complete rows p+1=2^h 5^w prod(children), h>=1,w>=0, and at most one parent for every vertex. These follow from exact E for the two source forests. No bound on the number of vertices, heights, degrees or charges is assumed.

## 1. Uniform five-variable excess strictly below one

Use P_p(Z,U)=Z^h U^w prod_child P_q-1, with P_p(2,5)=p. For a forest F with root product polynomial A_F and total charges H_F,W_F, define
epsilon_U(F)=5 A_{F,U}(2,5)/A_F(2,5)-W_F.
The analogous epsilon_Z uses 2 A_{F,Z}/A_F-H_F.

The derivative recursion L_p=(1+1/p)(w_p+sum_child L_q) gives
epsilon_U(F)=sum_v w_v(B_v-1),
where B_v=prod_{t on v-to-root path, including v}(1+1/t).
Ascending labels satisfy p_i>=2^i(v-1)+1. The product on this lower-bound sequence telescopes to (v+1)/(v-1+2^(-k)); hence B_v-1<2/(v-1). Therefore for W_F>0,
0<epsilon_U(F)<2 sum_v w_v/(v-1).
If W_F=0 the excess is exactly zero.

Select one child at each nonleaf. The selected edges partition the vertices into disjoint ascending paths starting at distinct actual leaves. Along a selected path, p_i+1>=2*5^w_i*p_(i-1), so p_i-1>=5^w_i*(p_(i-1)-1). Since 4w<=5^w-1,
w_i/(p_i-1) <= (1/4)(1/(p_(i-1)-1)-1/(p_i-1)).
A path with no charged vertex costs zero. Otherwise let r be its first charged vertex and w=w_r>0. The total path cost is strictly less than (w+1/4)/(r-1), by telescoping after r. If its leaf ell is pure, r-1>=2*5^w*ell-2 >= (14/15)*2*5^w*ell, and w+1/4<=5^w/4. The path bound is consequently <=15/(112 ell). This discount is the improvement over the earlier charge bound 65/48.

For pure leaves ell=2^h-1, h>=2, sum 1/ell <= (4/3)sum_{h>=2}2^-h=2/3. Thus pure-leaf paths cost at most 5/56. Charged leaves ell=2^h5^w-1 have ell-1 >=(4/5)2^h5^w; exclude (h,w)=(1,1), whose label 9 is composite. Distinct leaves have distinct pairs. Their path cost is at most (5/4)sum_{h,w>=1}(w+1/4)2^-h5^-w -5/32=5/16. Therefore epsilon_U<45/56.

Sharpen further: pure leaf exponents must be prime, so h=2,3 or odd>=5. Their reciprocal sum is bounded by 1/3+1/7+(32/31)sum_{h odd>=5}2^-h=338/651. The pure-leaf path cost is <=(15/112)(338/651)<7/100. For charged leaves h+w is odd, since otherwise 3 divides the label, which is >=9. Consequently 2^h5^w>=20 and ell-1 >=(9/10)2^h5^w. Exclude also (1,2), whose label is 49. The sums of (w+1/4)5^-w over positive odd and positive even w are respectively 5/18 and 7/72. The sums of 2^-h over positive even and odd h are 1/3 and 2/3. Therefore charged-leaf cost <=(10/9)((1/3)(5/18)+(2/3)(7/72))-1/20=607/4860<1/8. Combining gives the unconditional bound
0<=epsilon_U(F)<39/100.
The strict lower inequality holds iff W_F>0. These are infinite geometric sums, not numerical prime enumeration.

## 2. Exact reduced denominator and component recovery

For a root p, let W_p be the total charge in its complete tree T_p. If W_p>0 then epsilon_U(T_p)=k_p/p with integer k_p=5P_{p,U}(2,5)-W_p p satisfying 0<k_p<39p/100. Hence gcd(k_p,p)=1. If W_p=0 the excess vanishes.

Because distinct roots are distinct primes, summing these fractions cannot cancel any charged root denominator. If D=prod_{root p: W_p>0} p, and N=sum k_p D/p, then N mod p = k_p(D/p) mod p !=0 for every p|D. Thus the reduced denominator of epsilon_U(F) is exactly D (den(0)=1). Factoring D identifies every charged root, and k_p is the least positive residue of N*(D/p)^(-1) mod p. The complete tree below a given p is intrinsic, because every row is the full factorization of p+1. Equality of five-variable excesses is therefore equivalent to equality of charged root sets, and reconstructs all their complete components; it need not identify any uncharged components. Also k_p=-W_p*p mod 5. Since p is ordinary, p does not divide P_{p,U}(2,5) for W_p>0: U=5 is a simple root modulo p of P_p(2,U). This is not a claim of globally squarefree reduction of that polynomial.

For a pure complete tree not containing 3 or 7, all leaf exponents are odd primes >=5. The prior binary-excess estimate from the selected-path telescoping bound gives
0<epsilon_Z(T_p)<2 sum_leaves (h+1)/(ell-1)
<=2*(16/15)*sum_{h odd>=5}(h+1)2^-h=16/27.
Its reduced denominator is p. All root contributions to either excess are integer fractions with the root prime as denominator before cancellation, so no denominator p can cancel against a different root. Therefore lcm(den epsilon_Z(F),den epsilon_U(F)) detects every root except possibly pure components containing 3 or 7. At most two such components can occur because labels are globally distinct. The finite controls do not establish the absence of such invisible roots in general.

## 3. Exact H2 reformulation, not a denominator bound

For exact E=(2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p, a,e>=1, let D2,D5 be the two source forests, c=v5(2^a+1), X=c+W(D2), Y=H(D5). In the prior notation S2(Z,U)=U^c A_D2(Z,U). Its value at (2,5) is Q=2^a+1, and
epsilon_U(D2)=5 S2_U(2,5)/Q-X.
Writing D=den epsilon_U(D2), the preceding theorem gives
D=Q/gcd(Q,5 S2_U(2,5))=prod_{charged binary true roots p} p.

Use the previously derived charged-order quadratic theorem (charged-order-quadratic-20261205/PROOF.md), with its exact E and literal H2 hypotheses, not as a new Lean theorem. Its bound is a*2^v2(a)<=B(D)^2, where B(D)=max({10} union {ord_p(2)/2 : p|D}). Each p|D divides 2^a+1, so its order is even. In particular a<=max(100,(D-1)^2/4). Conversely D<=2^a+1. Thus on the literal target H2, a uniform bound on a is equivalent to a uniform bound on D. Since epsilon_U belongs to [0,39/100), it is also equivalent to finiteness of the set of such rational excess values. For a prescribed rational excess, possible a are restricted by the effective order bound computed from its denominator. This reformulates the known charged-order reduction using a single exact derivative invariant. It does not prove the requisite uniform denominator bound. Bounded real magnitude, convergence, or fixed transfer alone does not justify denominator boundedness.

## 4. Extension of the source Jacobian sign

Use S5=2 A_D5 and f=log(S2/(z^a+1)), g=log(S5/(u^e+1)), for z>=2,u>=5. Both source forests consist of genuine polynomials, positive and coordinatewise nondecreasing there. The ancestor expression for the excess holds at these points with 1/p replaced by 1/P_p(z,u), giving nonnegative excesses bounded above by their values at (2,5). Exact E gives Y>=1 since the odd part of 5^e+1 is at least 3 and v2(5^e+1)=1; the binary source balance gives 5^X=2^Y(1+2^-a)F(D2)>2^Y, so X>=1. In log coordinates s=log z,t=log u the prior Jacobian has entries
f_s=-Y+epsilon_2Z+a/(z^a+1), f_t=X+epsilon_2U,
g_s=Y+epsilon_5Z, g_t=-X+epsilon_5U+e/(u^e+1).
Because e/(u^e+1)<=1/6 and epsilon_5U<39/100,
g_t<-X+39/100+1/6<=-133/300, with |g_t|<X.
Also f_t>=X and g_s>=Y. If f_s>=0, det J<=-XY<0. Otherwise |f_s|<Y and f_s*g_t<XY, again det J<0. This removes the large-e and 8-not-dividing-e assumptions from the determinant sign (within exact E with a,e>=1). At the actual point the five-source discrepancy S5(2,U)-(U^e+1) has derivative <-(133/1500)(5^e+1), hence a simple zero. This sign result does not bound any moving degree or exponent.

## 5. Scope and checks

Direct sources: prior repository reports source-jacobian-20261207 (SOURCE_LIFT.md, TWO_VARIABLE.md, TARGET_H2.txt), charged-order-quadratic-20261205/PROOF.md, all-branches-prime-polynomials-20261207; the current ledger and selected earlier reports on closure, transfer, overlapping supports, direct root charge and component limits were compared. The exact literal H2 declaration is copied unchanged. The prior charged-order theorem is used at paper level. No independent reviewer or new Lean check in this turn. No claim of exhaustive literature or global novelty. The public problem-page search result remained OPEN, and Maciejewski arXiv:2605.20475v2 expressly does not prove finiteness; the earlier literature audit is inherited, not a full new reread.

Executed local standard-library verify.py (SHA256 693fec87ea92d4f07c245ac8a415ee1f86a5c4a4a71a5cc9a9705436274c1111) checks exact factorization, disjoint trees, coefficient derivatives vs recurrence, selected paths and denominator recovery. Its exact output verification.json is preserved. Finite root<=200000: 2663 local genuine trees, 2331 charged, 5625 selected paths; 104 disjoint forests, 499 root occurrences, 414 recovered charged components, 616 selected paths. The Wall source check (a,e)=(18,4) is outside H2. No finite test is the proof, no new H2 witness, no new formalization. The universal lemmas are above; H2 and #1052 remain unresolved.
