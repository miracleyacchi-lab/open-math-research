# Arbitrary a exact integer radial density r=nB via actual conormal cyclic cross repair

30 December 2026 JST. New elementary PAPER theorem eliminating coefficient-space size gates in integer first-width density. Let vector dimensions a,B,C, B>=2, integer 1<=n, 2n<=a and 2n<=C. At r=nB all genuine pure-point tangent sums have generic expected affine dimension min(aBC,r(a+B+C-2)). No assumption on order of B,C beyond sizes. Also an unequal-slot-size sufficient matching gate below. This is not a theorem for arbitrary fractional r or AOP globally; no Lean.

## 1. Exact baseline conormal decomposition

Let A=C^a, Cspace=C^C, Bspace=C^B with coordinate e_k. In slot k put n actual pure points
    x_(k,i) ⊗ e_k ⊗ z_(k,i), i=1,...,n.
Choose all W=A and C vectors generically. Write T∈A^*⊗Bspace^*⊗Cspace^* as B rows T_l:A×Cspace→C. Let U_l=span_i x_(l,i) and V_l=span_i z_(l,i), both dim n. B-arm tangent constraints T_l(x_(k,i),z_(k,i))=0 for EVERY l,k,i. Own A-arm and C-arm in slot l additionally force T_l(A,V_l)=0, T_l(U_l,Cspace)=0. Thus actual baseline conormal direct sum of row spaces W_l, defined on (A/U_l)×(Cspace/V_l), annihilating the r-n projected foreign radial pure points. These projected marks generic for a fixed slot l, with independent original factors; ordinary pure tensor basis shows rank min(r-n,(a-n)(C-n)). Hence
    dim W_l = max(0,D0),
    D0=(a-n)(C-n)-(r-n).
All row dimension opens meet in the common actual x,z space by irreducibility. If D0<=0 conormal zero at baseline; expected Delta below <=0, done.

## 2. Actual Cartesian cross evaluations have full required rank

For each ordered pair distinct slots k,l, consider W_l→C^{n(n-1)} sending T_l to its evaluations on x_(k,j),z_(k,i), i!=j. Claim generic rank exactly min(D0,n(n-1)) if D0>0. Indeed project into actual quotient (A/U_l)⊗(Cspace/V_l). In that space n x-labels of k and n z-labels of k each independent generic since n<=a-n and n<=C-n. Their full n² Cartesian grid pure tensors are independent. The other r-2n foreign owners (in neither k nor l) are generic independent pure choices, so after quotient by grid their span rank min(r-2n, remaining ambient) (pure tensors span quotient, take basis witnesses; generic rank open). Therefore grid plus all those labels span rank min((a-n)(C-n), n²+r-2n). The diagonal radial labels alone span r-n by §1. Subtracting radial rank proves rank of cross evaluations on W_l exactly min(D0,n(n-1)). All these are actual rank opens in x,z tuple, nonempty for each fixed k,l; finite common intersection. No arbitrary W_l or independent evaluation rows assumed.

## 3. Exact first-order divided owner-arm cancellation

Choose a cyclic bijection sigma(k) of slots with no fixed points (B>=2). Replace each B factor by
    e_k + epsilon c_(k,i) e_(sigma(k)),
with c_(k,i) distinct scalar constants in each slot. These are genuine pure-factor perturbations, first/last axes unchanged. Let T_l(epsilon) arbitrary actual conormal rows. At every epsilon, radial constraints from B arm same. The perturbed A arm at owner i in k, evaluated on x_(k,j), gives
    T_k(x_(k,j), z_(k,i))
       + epsilon c_(k,i) T_(sigma(k))(x_(k,j),z_(k,i))=0.
The perturbed C arm at owner j in k, evaluated on z_(k,i), gives same first term with coefficient c_(k,j) in second. Subtraction and division by epsilon (for nonzero epsilon) yields precisely
    (c_(k,i)-c_(k,j)) T_(sigma(k))(x_(k,j),z_(k,i))=0.
These divided equations are valid linear rows in span of the original genuine tangent matrix for epsilon nonzero and have finite constant coefficients; no approximation of original rank. Append them to the original linear conormal system. At epsilon=0 its kernel is direct sum of W_l with the cross evaluations from its unique predecessor k killed. By §2 each block has exact remaining dimension max(0,D0-n(n-1)). Total conormal at this augmented zero limit
    B max(0,D0-n(n-1)).
A nonzero rank minor of augmented system at epsilon=0 persists for actual finite epsilon, where those extra rows are redundant in genuine tangent constraint span. Hence true actual conormal dimension <= that number. But
    B(D0-n(n-1)) = aBC - r(a+B+C-2)
by r=nB. Ordinary parameter-count lower bound on conormal is max(0,that expression), so exact equality. This proves claimed expected affine rank, no finite seed/degree condition. It also applies for n=1 (no cross rows, baseline already exact).

## 4. Unequal slot sizes finite signed matching generalization

Let slots k have n_k>=1 marks, sum r, each own U_k,V_k dims n_k, n_k<=min(a,C). Baseline row conormal dims max(0,D_l) with
    D_l=(a-n_l)(C-n_l)-(r-n_l).
For a derangement permutation sigma suppose n_k<=min(a-n_(sigma(k)), C-n_(sigma(k))) (and r>=n_k+n_l automatic distinct slots), so Cartesian cross grid of source k independent in target quotient. Same proof gives target cross rank min(max(0,D_l), n_k(n_k-1)). Same actual pure perturbation with scalar differences bounds remaining conormal by
    sum_l max(0,D_l - n_(sigma^-1(l))(n_(sigma^-1(l))-1)).
Exact total sum WITHOUT max is aBC-r(a+B+C-2) since sum n_l(n_l-1)=sum n_l²-r. Thus when all these signed differences simultaneously nonnegative or simultaneously nonpositive, expected conormal lower bound meets actual upper, full expected rank. This is a literal finite signed assignment criterion, not generic fractional density; mixed signs require real coupling. In uniform n difference constant, automatic. Coordinate ranks and cross-evaluation arguments exact even if D_l<=0.

## 5. Limitations and new residual

For nearby fractional n/n+1 densities at large widths, D_n-D_(n+1)=a+C-2n-2, so mixed signs common and simple permutation cannot close. The extra baseline dependencies from overdetermined projected radial rows of high slots (D_l<0) are not consumed by §3, which only uses own crossed A/C overlaps. A true new cross derivative from these foreign radial dependencies may transfer additional rank to low rows. A promising two-column physical collision gadget is under development; no claim yet. This theorem is already a broad exact arbitrary-a integer density result and does not assume existing H3 Lean or prior V24 full ceiling.
