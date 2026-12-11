# Perfect rectangular H2: closure by three-owner punctured pole induction

2026-12-11 JST. RECT-H2, exact official definition blob e14cfa345c4ce68b585750a8d302e50e45d18b4e. **Mathematical proof of the perfect-budget subcase of RECT-H2**, not the complete RECT-H2 target (nonperfect budgets remain), not RECT-H3, not Lean-verified and not officially submitted/accepted. No claim of literature priority. This closes the previously unproved one-parameter seed obligation by a symbolic induction with four explicitly certified fixed bases.

## 1. Statement and previously established reductions

For 5 <= b < c < 2(b-1), suppose r=3bc/(b+c+1) is an integer. We prove full affine Segre tangent span at r actual triples, hence the expected complex generic rank r and the bounded integer witness in the official H2 statement for this perfect-budget subcase.

Dependencies, re-read and checked for their hypotheses in this turn:

- `Friedland/Workstreams/RECT-SHARED/2026-12-11/one-owned-punctured-fourier-and-three-owned-seed-reduction/PROOF.md`, commit 79d87eb201530e3bf50cb2520e107e8eb54655a3, blob e70710313605bf5723018095145b2ada3a5a52c8. Its one-owner theorem, adjacent construction and Euclidean reduction are used. The formerly unproved three-owner seed is proved below. Its graph count argument was rechecked, including the one-boundary and two-boundary replacement cases. No use of the prior finite scan as a universal proof.
- `Friedland/Research/2026-12-03/euclidean-pole-two-arm/PROOF.md`, blob e249b4d6b61bbc4c41a98f6369772bf65d2f34ca, and `Friedland/F061_BALANCED_TWO_ARM.md`, blob 1f56f4ca6e6805eadce00a0e96798e781dbe65a5. Ordinary independent two-arm rank theorem for counts in the middle range. The new punctured pole induction is explicitly proved here; it is not an application of the ordinary theorem to tied owner pairs.

Background: Friedland, On the generic and typical ranks of 3-tensors, arXiv:0805.3777, DOI 10.1016/j.laa.2011.05.008; Abo--Ottaviani--Peterson, Induction for secant varieties of Segre varieties, arXiv:math/0607191. These references are context, not assumptions of the unproved generic-rank conjecture.

## 2. The remaining local three-owner theorem (new)

For every integer h>=2, let A,B,C have dimensions 2h+3,3,2h+1. Take three full affine Segre tangents, 3h+3 additional C-only arms x⊗y⊗C, and 3h-3 additional A-only arms A⊗y⊗z. These arms generically span A⊗B⊗C.

The total radial C-pair count is q=3h+6 (including the three owners), and total A-pair count p=3h (including the three owners). The effective exact budget is q(2h+1)+p(2h+3)+3=3(2h+3)(2h+1). Each owner contributes one dimension beyond the two-arm sum's effective dimension count after accounting for the shared radial direction.

### 2.1 Literal punctured pole construction for h>=3

Use a low/high partition of A into n low coordinates α and m high coordinates i, and of C into l low coordinates β and k high coordinates j. In the target family n=h, m=h+3, l=h+2, k=h-1. We prove a more convenient intermediate square punctured rank statement below. All indices in the formulas are zero based. The three fixed owned cells are (α,β)=(0,0),(1,1),(2,2); n,l>=3. Write R_α=(x_α,y_α,1), S_β=(S_β,T_β,1) in B (the first scalar in the vector S_β is denoted by the same letter). At the three owned cells require x_a=S_a,y_a=T_a. At all other low-low cells require x_α != S_β, so the two vectors are independent. Require all x,y,S,T nonzero, all v_j != x_α, u_i != T_β. These conditions are preserved by the induction.

Take actual radial pairs in A×B:

- (a_α,R_α) at every low coordinate;
- (a_i,(1,0,0)) at every high coordinate;
- (a_i+Σ_α B_{iα}a_α,(0,u_i,1)) at every high coordinate.

Take actual A-arm pairs in B×C:

- (S_β,c_β) at every low coordinate;
- ((0,1,0),c_j) at every high coordinate;
- ((v_j,0,1),c_j+Σ_β C_{jβ}c_β) at every high coordinate.

The matrices B_{iα}, C_{jβ} are free amplitudes, not additional tensor factors. The three matched low pairs and their B-arms constitute the three actual full tangents. All other pairs are pure arms. Counts are q=n+2m, p=l+2k. All equations below refer to the very same factors.

A dual tensor is a grid of B-covectors H. At every unowned low-low cell, the base equations give

    H_{αβ}=z_{αβ}N_{αβ},
    N_{αβ}=(y_α-T_β,S_β-x_α,x_α T_β-y_α S_β).

At the three owned cells the B-arm makes the entire covector zero. Omit those three scalar variables. At high-low cells the two base constraints make H a multiple of (0,1,-T_β), and the additional high-row radial constraint gives uniquely

    H_{iβ}=-Σ_α B_{iα} z_{αβ} [(0,u_i,1)·N_{αβ}]
                       (0,1,-T_β)/(u_i-T_β).

Here and below the holes contribute zero. At low-high cells the symmetric calculation gives

    H_{αj}=-Σ_β C_{jβ} z_{αβ} [(v_j,0,1)·N_{αβ}]
                       (1,0,-x_α)/(v_j-x_α).

At high-high cells H=(0,0,w_{ij}). The two extra constraints give two expressions for w_{ij}; their equality is the only remaining equation. Substituting the preceding formulas cancels the x_α T_β cross terms, giving the actual reduced matrix

    K_{(i,j),(α,β)} = B_{iα} C_{jβ} [
       - x_α y_α (v_j-S_β)/(v_j-x_α)
       + T_β S_β (u_i-y_α)/(u_i-T_β) ].

Columns are indexed by all n*l unowned low-low pairs (i.e. all pairs except the three holes), rows by all m*k high-high pairs. Every remaining entry of H is uniquely reconstructed from the scalar variables, so the conormal is LINEARLY ISOMORPHIC to ker K, including the exact tied owner constraints. This derivation does not assume independently generic entries of K. At the target shape mk=nl-3; K is square. The owner equalities cause no invalid denominator, because only the unowned low-low pairs require x_α != S_β.

### 2.2 Three fixed punctured bases

For n=3,4,5 take m=l=3,k=n-1. Choose x_α=α+1, y_α=x_α^2+2; S_β=x_β, T_β=y_β for β=0,1,2. Take u=(20,23,27), v=(12,13,...,12+k-1). Set B_{iα}=(i+1)^(α+1), C_{jβ}=(j+2)^(β+1). All restrictions hold, including exactly the three specified holes. Order row and column pairs lexicographically and omit the holes. Exact rational determinants, computed by the included check.py, are:

| n | K size | determinant |
|---|---|---|
| 3 | 6 | -862548963453590338188/2519825 |
| 4 | 9 | 36185534139617040990369324936642048/2784406625 |
| 5 | 12 | -3249333852788105467715604906672868491264/111487641265 |

Thus all three are nonzero. They can also be checked using only finite-field elimination at p=1009: determinant residues 972,676,70, respectively (denominators invertible); at p=1013 residues 603,776,937. This is a fixed finite set of arithmetic certificates, not a search growing with h.

### 2.3 Pole step II: preserve all three holes while growing n and k by three

Suppose m=l=3, n>=3, k=n-1, with a full square K and the three holes among retained low rows and columns. Append m=3 NEW low rows α and l=3 NEW high columns j. Extend the B amplitude columns by I_m and the C amplitude rows by I_l. Choose a rational H nonzero and distinct from all old x_α, v_j and S_β. Choose new y_α nonzero. Put new x_α=H+η X_α and new v_j=H+η V_j, with distinct rational slopes across the two lists. All old parameters, including all three owner equalities, stay fixed. No new low row can create an owned coincidence, because its x is near H, distinct from all S_β for sufficiently small nonzero η.

There are 9 new rows of K, namely (i,new j), and 9 new columns, namely (new α,β). A pole occurs only in entries with both new j and new α. By the identity amplitudes the new-row/new-column block's leading coefficient at η^(-1) is diagonal after ordering the new rows and columns correspondingly: for i=α_new and j_new=β its entry is

    -H y_α (H-S_β)/(V_j-X_α),

which is nonzero. All other three blocks of the augmented matrix are regular at η=0. Multiply every new row by η. The determinant at η=0 is, up to a permutation sign, the product of the old nonzero determinant and these nine nonzero coefficients. Hence the determinant as a rational function is nonzero. Choose finite nonzero rational η avoiding its finitely many zeros and poles and the finitely many forbidden equalities. The full punctured rank is achieved with actual finite factors. The three holes remain fixed. This proves the intermediate shape m=l=3,k=n-1 for every n>=3 by starting at the matching residue n=3,4,5 and iterating. No assumptions about the determinant of a large new dimension are required.

### 2.4 Pole step I: reach the desired h-family

At n=h,k=h-1 start with the intermediate m=l=3 shape. Append n=h NEW high rows i and k=h-1 NEW low columns β. Extend B by I_n as new rows and C by I_k as new columns. Choose a rational H nonzero and distinct from all old u_i,T_β,y_α; choose new S_β nonzero and distinct from all x_α. Put new u_i=H+η U_i and new T_β=H+η T'_β, with distinct slopes across the lists. All old owned pairs are retained and new columns introduce no new owner collisions. The only poles at η=0 occur at new i,new β. The new-row/new-column pole block (new i,j) versus (α,new β) is diagonal using the identity amplitudes, with nonzero entries

    H S_β (H-y_α)/(U_i-T'_β).

There are n*k such rows and columns. Scaling the new rows by η yields a block triangular limit with old K and this invertible diagonal block. The resulting nonzero rational determinant gives some finite nonzero rational η meeting all requirements. The shape now is n=h,m=h+3,l=h+2,k=h-1, with three holes. Hence q=n+2m=3h+6, p=l+2k=3h, dimensions n+m=2h+3,l+k=2h+1, and actual dual conormal zero. This is the requested three-owner theorem for every h>=3.

### 2.5 Fixed h=2 base

For h=2, dimensions 7×3×5, q=12,p=6. The included seed2.py specifies all actual integer factors explicitly, not a random search. Three owners are coordinate triples. Include all 12 C-arm pairs, the three owned A arms omitting their own A coordinate (the redundant radial vector), the three owned B arms omitting their own B coordinate, and the three extra A-arm pairs. This gives a literal 105-by-105 integer tangent matrix. Its determinant is 353 modulo 1009 and 988 modulo 1013, with exact scalar Gaussian elimination independently executed. Thus the determinant is nonzero in characteristic zero. This completes the only additional fixed base and proves the seed theorem for ALL h>=2.

## 3. Close every perfect rectangular H2 using the earlier exact reduction

For the perfect format put g=gcd(r,c), e=c/g, n=r/g=e+s. From r/c=3b/(b+c+1), r>c and r/c<3/2, we obtain 1<=s<e/2. Coprimality gcd(e,s)=1 and perfect equality give

    b(2e-s)=n(ge+1), b=-1 mod e, n|3b.

If b=e-1 then c=ge<2(e-2), so g=1, c=e=b+1, r=3b/2 and b even. The earlier adjacent proof applies: split the second axis into width-two planes, third axis into a common line and private planes, three marks per matching 3×2×3 block. Each diagonal is full by ordinary three-mark matrix-slice saturation (three radial pairs and one own matrix tangent per C slice); each 3×2×2 cross is full by the ordinary two-arm theorem with three pairs each. All local nonzero minors coexist on the common actual supported parameter space. Thus this case full.

Otherwise b>=2e-1. If n|b put t=b/n, k=t-(st+1)/e. The arithmetic gives t>=2,1<=k<t, ek+st=et-1, and p=t+k=g. The earlier symbolic one-owner punctured Fourier theorem applies at e×3×t with q=n,p=g. To recall its precise scope: one actual full mark, q-1 extra C arms, p-1 extra A arms at the exact budget qt+pe+1=3et. Its actual coefficient equations and path exclusion were rechecked, including endpoint cases. Divide b into n t-sectors, one owned mark each, all n radial pairs shared across them, with g-1 outside A pairs in each sector. This proves fullness for the local e×3×b block with n full owners and (g-1)n external A arms, by a finite product of the local nonzero minors on the common factors.

If n does not divide b then 3|n and gcd(e,3)=1. Put t=3b/n, k=t-(st+3)/e. Then t>=3, 0<=k<t, gcd(e,t)=1, ek+st=et-3, and p=t+k=3g, q=e+s=n are both multiples of three. Use a three-owner local sector e×3×t with q total radial C pairs and p total A pairs. Its exact effective budget is qt+pe+3=3et. The Euclidean reduction from the pinned proof is recalled to show precisely how the new theorem suffices.

If e>=t+3 set e'=e-t, s'=s-(t-k). The relation shows s't=e'(t-k)-3>=0, s'<e', and e'>=3. The new relation is e'k+s't=e't-3. The count q'=e'+s'=q-(3t-p) remains divisible by3, and p unchanged. Fullness in the smaller e'×3×t sector implies fullness in the original: embed old A factors in the old subspace, add t new A coordinates and 3t-p pure radial pairs supported there. The p A pairs, including owned ones, project to the ordinary two-arm problem in the new t×3×t sector with counts p and 3t-p, both in [t,2t]. The ordinary exact two-arm theorem supplies full span there. Old and new local rank conditions are nonzero polynomial opens in common p pair parameters and their private factors; the old owner's B arms and old radial pairs stay in the old A subspace. Hence the supported construction is genuinely full in both sectors. The same holds swapping the two long axes. Repeatedly subtract the smaller long dimension when the difference is at least three. The sum strictly decreases and dimensions >=3, coprimality, nonnegative remainder counts and divisibility by3 persist.

If s=0, then e divides3, e=3, all three radial labels are owners; choose independent first factors and generic independent B,C owned factors. In each A slice the own matrix tangent leaves (3-1)(t-1) dimensions and the other two radial evaluations remove two (use independent coordinate owned factors), leaving 2t-4. The remaining p-3=2t-4 actual external A probes, rank-one pairs in B×C, span each scalar conormal dual by generic independent evaluations; the nonzero minors coexist. k=0 is symmetric. These bases full.

Else the terminal dimensions are e=t+d,d=1 or2 (coprime and both >=3). With H0=t-k, the relation is (s-H0)t=dH0-3. At d=1 necessarily H0=s=3, so p=2t-3 and q=t+4 cannot both be divisible by3. At d=2 only t is possible on the right as a multiple of t (zero would require 2H0=3); hence t=2h+1, h>=2, e=2h+3, k=h-1, s=h+3. This is exactly the three-owner family proved in Section2, with q=3h+6,p=3h. Therefore every reduced sector is full. Reverse every subtraction to prove the original three-owner sector. Divide b=(n/3)t into n/3 sectors each owning three labels, and allocate p-3=3g-3 outside A pairs to each. The count of outside A pairs is (n/3)(3g-3)=(g-1)n. Shared actual radial pairs and owned/other A pairs give all local minors on one irreducible supported factor space by surjective local coordinate projections. Hence all sectors full simultaneously. This proves local e×3×b full span with n owned full marks and (g-1)n external first-only arms also when n does not divide b.

Finally in the original 3×b×c tensor, split the largest axis into g blocks of dimension e, each with n full labels, r=gn. All other labels provide exactly (g-1)n external first-axis-only arms to a given block after permuting axes. Each block has zero conormal by the local proof; its nonzero rank minor pulls back to a nonzero polynomial on the common product space of original allowed factors (local relevant factors freely variable), so the finitely many local rank opens intersect. All original arms split by their support and free variation on the largest axis. Therefore the global original tangent map is onto at r. The proof is uniform in every perfect admissible b,c, not a finite classification.

## 4. From full original span to the bounded official statement

The original sum-of-r-rank-one polynomial map has a nonzero full-row Jacobian minor of size 3bc. Each entry has degree at most two in the original factor variables, so the total degree of this minor is at most 6bc. A nonzero multivariate polynomial of total degree <=6bc cannot vanish at every point of the product of {0,...,6bc}, by induction on variables and the univariate root bound. Hence there exist original factors with every coordinate in this grid and the full-row minor nonzero. They are fixed BEFORE every target tensor. The linear tangent map is then surjective over C, which is exactly the existential bounded-factor witness required by official H2 for perfect budgets. Dominance and the tangent-dimension lower bound give generic rank r.

## 5. Exact verification and remaining scope

Executed bases.log: exact rational determinants and 6 modular determinant/rank plus 6 actual small literal ranks. seed2.log: fixed 105-square minor residues353,988. replay.log: fixed rational recursive data (for control only choose η=1/1009 in step II, 1/1019 in step I; the proof needs existence avoiding finitely many exceptional η, not this particular choice). 14 h profiles 3..12,15,18,21,24, each at primes100003 and100019 (28/28 reduced ranks, largest621-square); actual full original LOCAL three-owner arm matrices for h3..8 at both primes (12/12, largest969 rows). All completed checks pass without rank-dependent retries. One initial replay import failed due to a local `check.py` name collision; corrected by running the old h2 script separately, then replacing its replay with explicit seed2.py. No mathematical inference from that failed import.

The new theorem proves the remaining seed via finite fixed base certificates AND two symbolic pole growth steps, not by extrapolating finite checks. It depends on prior paper-level one-owner and ordinary two-arm theorems; their entire historical certificate suites were not rerun. No giant global original H2 Jacobian assembled. This is complete at the mathematical level for the PERFECT H2 subcase only. No universal nonperfect H2 or general H3 claim. No Lean/kernel checker or official submission/acceptance. No all-history novelty audit. Future focus: nonperfect H2 where σ=r(b+c+1)-3bc>0 and the general rectangular H3. Do not relabel the full official targets proved.
