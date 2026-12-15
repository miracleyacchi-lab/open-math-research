# RECT-H3 G10–G12: positive non-equality layers with even residuals (arbitrary ownership remainder)
2026-12-15 JST. Paper-level continuation; strict original H3, no Lean certification. Define L=a+b-2, R=ceil(abc/(L+c)), E=ab-R, f(t)=t(L-t+1), sigma=RL-cE, 0<=sigma<L+c. Here 4<=a<=b<c<(a-1)(b-1).

## G10. A complete reserved-star complement
For every integer t>=16 and 3<=h<=floor(t^2/16), there is I subset {1,...,t-1} of total weight h such that the complement, and every initial segment of that complement, has complete integer subset sums (from zero up to its total). If h<t take I={h}: 1,2 remain, and the successive interval criterion proves completeness (even a missing 3 is allowed). Otherwise set k=ceil(t/2)-1 and M=floor(t/6). Sums of m distinct weights in [k,t-1] attain every integer between A_m=mk+m(m-1)/2 and B_m=m(t-1)-m(m-1)/2, by distributing the increment over m nondecreasing offsets between 0 and t-k-m. For m<M the difference A_(m+1)-B_m=k-m(t-1-k-m). For m=1 it is 2k+2-t<=1. For 2<=m<M, t-1-k-m>=t/3-1 and 2(t/3-1)>=k-1, so the difference is <=1. (M>=2.) Also B_M>=M(t-M)>=(t/6-1)5t/6>=t^2/16 for t>=16. The union contains [k,floor(t^2/16)], so choose I of sum h. The complement contains 1,...,k-1, of sum >=t-2 (use k-1>=t/2-2 and t>=16). Every remaining weight <=t-1 meets the successive interval criterion. QED.

## G11. Uniform scalar gate for positive non-equality
Assume t>=16, 2<=t<=a, E=f(t)+d, 6<=d<=2 floor(t^2/16), d even. No upper bound d<L-2t is required. From f(t)<=E<=abL/(L+b+1) and G3 arithmetic, t<a/2, L>=4t. Further
R=(a-t)(b-t)+t-d>=L+1:
at a=b=2t+1, R-L-1=t^2-t-d>=0, and increasing either a or b increases this difference.
For any owner size s in [1,t-1] write j=t-s, A=a-s, B=b-s, l=t-floor(s/2)=ceil((t+j)/2). Then A,B>=2l, j<=l-1, and the raw scalar residual
D_s=E-f(s)=j(A+B-1-j)+d <= (l-1)(A+B-l)+d.
We have l>=ceil((t+1)/2), so l(l-1)>=(t^2-1)/4 and d<=l(l-1)/2 (integer d even; for odd t use t^2 mod 16 >=1). Consider any external ordered bidirectional stars whose active labels lie in a suffix of length <=l of each donor (all other labels contribute independent scalar radials). For rank r>=2, G8 bounds total loss by e*delta_l(r)/(l(l-1)), where e is total directed ordinary crosses, delta_l(r)=floor(max(2l-r,0)^2/4). If e<=D_s+1, write z=A+B-4l>=0 and x=2l-r. For x>=2,
loss <= x^2/4 * (3+z/l+(d+1)/(l(l-1))) <= x^2+xz <= (A-r)(B-r).
If x<2, loss is zero. If e=D_s-1, the parenthesis is <=3.5+z/l, giving spare x^2/8, hence >=1 at rank 2; this pays the bridge penalty of G2. Rank one excluded by radials even after dropping the special bridge label: R-s-1>=A+B-1, since R>=L+1 and s>=1. Thus any D_s or D_s+1 such ordinary crossings kill the whole scalar kernel, and D_s-1 leave exactly one dimension on which a CLEAN G2 shared last-star bridge works. All these incidence gates are uniform in the number of donor groups. For singleton s=1 we have l=t, allowing every external group of size <=t. For intermediate s the smaller active suffix is sufficient. QED.

## G12. Full H3 on the positive even band
For all integers 4<=a<=b<c<(a-1)(b-1) and 16<=t<=a with
    E=f(t)+d,   d even,   6<=d<=2 floor(t^2/16),
the actual H3 tangent map is surjective at R points and on the stipulated integer grid. In particular this covers every such d in the open interval f(t)<E<f(t+1), but the additional inequality d<L-2t is unnecessary. No congruence on R,c,L, nor restriction on the ownership remainder, parity of smaller kernels, or aspect ratio beyond the stated d/t bound. Full H3 outside this band is NOT claimed.

### 1. Integers and pure kernels
If R>=tc, use c axis groups of t owners and all R radial pairs (promote the remainder later). The pure residual on each is d. A complete external t rectangle provides t(t-1)>=d actual crossing tests, by the independent projected row and column directions since 2t<=a, and independent remaining generic radials. Route cyclically as in the uniform prefix theorem; all components die. Equivalently use the reserved set I of G10 and the same cycle. Hence suppose R<tc.

Write n=tc-R=(t-1)u+q with 0<=q<=t-2, eta=1 if q>0 else 0, s=t-q if q>0, and v=c-u-eta. Use u singleton groups, eta intermediate s-owner group, v t-owner groups. Exactly R marked labels. Pure kernels:
  D_1=(t-1)(L-t)+d, D_s=q(L-2t+q+1)+d (if eta=1), D_t=d.
  u D_1 + eta D_s + vd = 2(v T + eta T_s)-sigma,
where T=t(t-1)/2, T_s=s(s-1)/2, as follows by summing E-iL+i(i-1) over all c groups. In all formulas involving eta D_s or eta T_s use zero if absent.

Since sigma=c(t(t-1)-d)-nL, we have u<=tc/L. Also n>(t(t-1)-d-1)c/L-1>(7t^2/8-t-3)/2>=6(t-1) for t>=16, using c>=L/2+2 and d<=t^2/8. Thus u>=6, v>=3c/4-1>=2. This deliberately loose constant simplifies bridge placements.

### 2. Reserve the residual on all t-owner groups
Put h=d/2. In each t-group reserve the SAME weight set I from G10; send its selected leading stars to the next t-group in a single cycle. Each such recipient gets exactly d directed tests from one distinct t-group. By 2t<=a, all products of the t-by-t donor rectangle, including its radial diagonal, are independent in the quotient by the recipient's own owner directions. All remaining projected radial pairs impose independent conditions up to capacity; hence any d chosen crossings in this rectangle kill its dimension-d scalar kernel. This is the coordinate product argument of the uniform prefix proof. Only the ordinary residual on the u singles and intermediate group remains. All unused stars on each t-group have weights J={1,...,t-1} minus I, of sum T-h, with complete subset sums for J and every prefix. In particular 1 is available. The budget is now
  u D_1 + eta D_s = 2(v(T-h)+eta T_s)-sigma.

### 3. Parity and bridge preloads
Pair all odd singleton demands in order. If there is one last odd singleton and the intermediate demand is odd, pair it with that intermediate. If exactly one odd source remains unpaired after this, round its ordinary demand UP by one. (At most one is unpaired.) Each odd paired source receives D_i-1 ordinary crosses and one final shared bridge equation in the sense of G2. Others receive D_i ordinary crosses, except a rounded unmatched odd source receives D_i+1. Denote the resulting integral half-weight bin lengths by H_i.
Let B0 be the number of paired slots; B0<= (u+1)/2. If B0>0 then D_1 is odd, and u>=6 implies B0>=3. Reserve the last star (weight one) from B0 distinct t-groups, one per pair, and assign all their other remaining stars (weights J minus 1) to the FIRST singleton of the NEXT pair cyclically. No such ordinary assignment goes to a partner of its own reserved bridge. All first singletons distinct. If the intermediate exists, put its entire star list 1,...,s-1 into singleton #2 (one-based); this singleton is not a first singleton of any pair and is never the intermediate's bridge partner (mixed pair, if any, is last). All preloads <=T; H_1>=((t-1)(L-t)+d-1)/2>=3T. There is no self routing. Reserve the B0 groups from all further ordinary allocations.

### 4. Intermediate group allocation
If eta=1, put l=ceil((t+q)/2). On untouched t-groups the stars J intersected with [1,l-1] are on the last l labels of each group and have complete subset sums (G10). Their weight capacity P_l>=l(l-1)/2-h>=l(l-1)/4, since d=2h<=l(l-1)/2. Fill the intermediate half-budget H_s with p=ceil(H_s/P_l) such groups, full copies followed by any subset of the prescribed last amount. We check availability before doing so. Because l(l-1)>=q(t-1) (from (t-q)(t-q-2)>=0) and H_s<=(q(L-t-1)+d+1)/2,
  p <= 2(L-t-1)/(t-1)+2(d+1)/(l(l-1))+1
    <= 2L/(t-1)+2.
Here 2(d+1)/(l(l-1))<=1+2/(l(l-1)), and the slack 2(t+1)/(t-1)>2 exceeds the extra term. If no intermediate set p=0.
In either case
  v-B0-u >= c(1-5t/(2L))-3/2
    >= L/2-5t/4+1/2-5t/L
    >= 3L/16-3/4.
Since t>=16,L>=4t>=64, (3/16-2/(t-1))L>= (3/16-2/15)*64=52/15>11/4. Hence v-B0-p>=u. This gives enough t-groups for intermediate allocation and at least u entirely untouched groups thereafter. No intermediate ordinary tests occur on a bridge donor.

### 5. Exact residual packing without rounding losses
Deduct all preloads from the singleton half-weight bins, and put all remaining star supply minus required vacancy into a single waste bin. This capacity is nonnegative: the total ordinary and reserved shared weight is
  (uD_1+eta D_s + epsilon)/2,
where epsilon is 1 iff there is one unmatched odd source, else 0. The parity of uD_1+eta D_s equals that of sigma by the budget, hence sigma>=epsilon.
All remaining unassigned stars belong to t-groups, including at least u completely untouched J lists. Process them in nonincreasing weight. For a current weight w, each untouched J-list contains smaller weights totalling at least w-1 by completeness, and these have not yet been assigned. (If w=1, the lower bound is zero.) Thus total vacant capacity is at least w+u(w-1)>(u+1)(w-1). At least one of u singleton bins and one waste bin can accept the current star, for otherwise the integer total vacancy is <=(u+1)(w-1). Induct until zero vacancy; discard the waste stars. There is no dependence on a finite search or special congruence.

### 6. Actual geometric rank and integer grid
The t-group kernels vanish by step 2 with only their assigned ordinary tests. For every singleton and the intermediate group, G11 applies to its entire ordinary graph list, with l=t and l=ceil((t+q)/2) respectively. It gives exact scalar residual zero or one as assigned. Every shared last star is CLEAN for its two partners: its reserved donor contributes ordinary stars only to the next pair, and its other reserved I stars only to t-targets. The intermediate's own stars went wholly to singleton #2, never to its partner; the intermediate receives ordinary tests only from t-groups. All singleton labels are outside all donor groups. G2 therefore kills each pair of one-dimensional kernels. Its normalized shared test cost uses the same fixed-rank incidence with G8's improved ordinary loss bound, and G11 provides the spare rank-two condition; rank one excluded as there. No need to simultaneously specialize pairs differently; the finite intersection of all separate nonempty rank opens on the irreducible actual-pair space is nonempty.

For each donor group use actual third factors z_i=e_group+epsilon^(i+1)e_target for a center i (0-based), replacing e_target by sum of the two axes for a shared star and using zero perturbation for unused centers. For each ordered pair i<j within the donor, the corresponding difference of actual first and second tangent-arm conormal equations at x_i,y_j (and reversed pair) divided by epsilon^(i+1) gives the assigned cross tests at zero. Pure owner equations are obtained at zero from the original equations. The normalized augmented limit thus has zero conormal kernel. A full minor stays nonzero for some nonzero epsilon, at which all added rows are genuine consequences of the original tangent conditions. All R actual pairs are retained. A nonzero abc-row tangent minor is a polynomial of total degree <=2abc in the factor coordinates. Iterating the univariate root bound produces a nonzero value in the grid {0,...,2abc} for every scalar coordinate, exactly H3. QED.

## Scope and limitations
This is a new extension within this proof route to positive NON-equality residual, including all ownership remainder q and parities of smaller owner groups, not a proof of arbitrary H3. In particular no treatment here of d odd, d=2 or 4, d>2 floor(t^2/16), t<16, or general negative slack allocations. Some such cases may be handled by existing archive routes. No independent archive-wide priority claim. No Lean verification, official submission, or peer review. The even band was chosen because a single common reserved set spends all t-target residuals in whole stars, while keeping the supply for smaller groups complete.
