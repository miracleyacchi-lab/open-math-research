# Two-ray bounded-defect switch blocks and multi-ray square obstruction (2026-12-20 JST)

Status M (paper, section 3 depends on ESS), C (arithmetic regression), O (all original targets). Not Lean checked. Main c5afb9799e39e9c0a0c75d80be6601272225bc6f; parent and both children read from official main: parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, R2 blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. PR #169273 merged 2026-12-05T00:05:04Z; official page lists both R2 children open. Sibling R3.H1 has 8|e. All original premises, both e parities retained. Workflow, verification pins, storage guard, ledger opening, exceptional-defect-checkpoints-20261209 and prior local persistent-critical-20261220 proof consulted. Full ledger/newness audit incomplete. Immutable small report rather than overwriting the oversized ledger; no official submission.

## 1. Exact model
Fix positive integers A,B and s upward rays, possibly finite. Each update replaces x by m*x-1 with integer m>=2. Prefix abundance telescopes to N_i/x_i, where N_i multiplies by m at an update. Absorb any fixed finite abundance factor into rational target A/B. Let P=prod x_i, N=prod N_i, D=A*P-B*N. Assume D>0 at every frontier considered, as holds for finite prefixes of infinite rays whose product has rational limit A/B. No bounded defect or ray count is assumed for actual H2.

Updating x gives D'=mD-A*P/x. For distinct coordinates x,y, other endpoint product R, new labels x'=mx-1, y'=ny-1, defects D_x,D_y,D_xy, the exact square identity is
D_xy=n D_x+m D_y-mn D+A R.

## 2. Elementary nonbranching, arbitrary s
Let H>=1, low mean 1<=D<=H. If D,D_x,D_y are low and x,y>=4H^2, then m,n>=4H by the update formula. Positivity of D_xy would imply
1<D_x/(mD)+D_y/(nD)+AR/(mnD)<=1/4+1/4+1/(ny)<1,
using AR=(mD-D_x)/y. Thus at most one low successor exists in the large-endpoint quadrant. For incoming edges, if D_x,D_y are low and D_xy>0, then nD_x>AR(mx-1)>=AR*m*(x-1/2) and mD_y>AR(ny-1)>=AR*n*(y-1/2). Multiplication gives D_x D_y>(AR)^2(x-1/2)(y-1/2), impossible for x,y>=H+1. The low graph restricted to large endpoints therefore has at most one predecessor and one successor per vertex. Neither smoothness nor fixed repeated-base set is needed. No bound on component length follows.

## 3. Two-ray switch-block exclusion, arbitrary run length
Theorem. Fix A,H>=1 and a finite prime set S. In the two-coordinate model assume all multipliers have prime factors in S. There is finite T(A,H,S) such that no block Y X^k Y, k>=1 arbitrary, with both starting endpoints >T has every frontier defect in [1,H]. Same with axes exchanged. B and initial numerators may vary. No primality is needed for this abstract statement; no effective height bound for T is claimed.

Use ESS: a fixed linear equation in a fixed finite-rank multiplicative group has finitely many nondegenerate solutions with RHS 1. In homogeneous form a minimal zero subsum has finitely many projective ratios by normalizing one nonzero term. Evertse, Schlickewei, Schmidt, Annals of Mathematics 155 (2002), 807–836, DOI 10.2307/3062133, https://annals.math.princeton.edu/2002/155-3/p04. External theorem, not Lean checked.

First, consecutive updates in the same coordinate with other endpoint q fixed give defects u,v,w, m u=Aq+v, m' v=Aq+w. If w!=v, then m'v-mu=w-v. For u,v,w in [1,H], nondegenerate two-variable S-unit finiteness bounds the possibilities for m,m', hence q. Uniformly for these states, sufficiently large q forces w=v. Thus after the first update of any same-coordinate run at large q, all resulting defects equal the first resulting defect, and all subsequent multipliers are constant.

Suppose counterexample blocks have starting endpoints x,y tending to infinity. First Y update multiplier l, defects d0,d1; first X update multiplier m0, resulting defect d2; final Y update multiplier n, resulting defect ds. Pass to subsequence fixing d0,d1,d2,ds. All remaining X updates have defect d2 and multiplier M=m0*d1/d2. For k=1 M may be rational, with prime support contained in S union primes <=H. Put K=M^k and c=d0*d2/d1. We have l*d0=A*x+d1 and m0*d1=A*y'+d2, y'=l*y-1, so l,M->infinity. Iterating x'=mx-1 through X gives
A*x_k=c*K*l-d2*K-A*(K-1)/(M-1).
Final update n*d2=A*x_k+ds. Multiply by M-1 and expand:
d2*M*n - d2*n - c*M*K*l + c*K*l + d2*M*K + (A-d2)*K - ds*M + ds-A = 0. (1)
All variable monomials lie in the same finitely generated rational multiplicative group; coefficients fixed. Omit zero coefficients. Since l,M->infinity and K>=M, n/(K*l)->d0/d1. Terms d2*M*n and -c*M*K*l dominate every other term in absolute value by a factor tending to infinity. Also n*d2<c*K*l eventually, because d2*K+A*(K-1)/(M-1)>ds.

Choose a minimal zero subsum containing d2*M*n, nondegenerate because any smaller zero subsum not containing that term can be removed. Fix its subset of indices by subsequence. Projective ESS finiteness gives a finite set of nonzero ratios to d2*M*n. No smaller term can belong since its ratio tends to zero. Only the dominant pair can remain, but exact cancellation contradicts n*d2<c*K*l. Thus the uniform cutoff exists with no bound on k or multiplier size.

For every fair interleaving (both rays advanced infinitely) of two infinite S-smooth rays with rational abundance product, for every H each sufficiently late complete switch block contains a defect >H. A low path in the sufficiently late quadrant has at most one switch. In particular no fair interleaving has eventually bounded D. This does not prove irrationality for arbitrary two-ray products: D may be unbounded. For H2 S={2,5}; in a limit with exactly two infinite unary rays and finitely many other vertices, divide limiting abundance by the finite rational factor for A/B. Both e parities and the 8|e sibling are allowed. Moving repeated bases with a fixed finite persistent base set admit the same theorem; no uniform T across varying S is asserted. D is NOT the earlier binary prefix defect 5^(X-W)R-2^k. No bound on its bad-prefix count follows without a new bridge.

## 4. Improved elementary uniform tail without leaf count bound
For any UPN with at most k repeated odd bases (moving allowed), ordinary leaf l has l+1=2^h prod r_i^w_i, h>=1. Assign each ordinary vertex consistently to a descendant leaf; unique ordinary parent makes each class a chain, p'-1>=2(p-1). For integer T>=4, H=ceil(log2(T+1)), leaves <=T number <=H(H+1)^k, each chain contributes <=2/T in labels >T. For leaves >T split l+1 into half-open dyadic shells [2^j(T+1),2^(j+1)(T+1)). For each tuple of odd-base exponents at most one h occurs, with <=(H+j+2)^k tuples. Each chain contributes <=2/(l-1)<=4/(l+1). Hence
sum_(ordinary p>T) 1/p <= 2H(H+1)^k/T + 4/(T+1) sum_(j>=0) 2^(-j)(H+j+2)^k.
For k=1 this is <=2H(H+1)/T+8(H+3)/(T+1). This is O_k((log T)^(k+1)/T), uniform over moving bases, all exponents and leaf counts. It improves the earlier 15/sqrt(T) asymptotically, not an absolute leaf bound. No uniform constant for unbounded k.

## 5. Scope and tests
No parent or child closes: actual H2 does not imply bounded D or exactly two rays. Fixed-leaf child needs to exclude multi-ray limits with large defects, and leaf child needs to exclude unbounded leaf count. No exact A/B/C resource measurement or complete archival priority claim. No Lean or checker run. Python Fraction regression: 486 prefix recurrences, 6144 arbitrary-length block identities, 1323 squares. Independent JavaScript BigInt: 6144 expanded block identities, 1323 squares. Synthetic integers, not UPN examples. Reproduce with check.py and replay.js.
