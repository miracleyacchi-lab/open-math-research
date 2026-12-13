# Refined uniform bands: 183 fewer scheduled formats

## Scope and status

This improves the previous uniform-carry-and-closed-schur argument, keeping its actual fixed allocation, integer point count, pair and triple geometry. It uses 13 unbounded ratio bands rather than individual format certificates. Exactly 183 of the 495 compact schedules are in the union: the remaining finite schedule inventory would be 312 (880 originally, minus the earlier 385, minus these 183). This does not remove the 107 literal anchors, and the odd result still needs the restricted triple-overmark geometry. All old Lean sources are kept. The new analytic proof is not yet integrated with the exact Lean allocation; no official proof/submission claim.

## Common allocation and bounds

Let a>=15, m>=a, L=2m-2, D=a+L, r=ceil(am²/D), v=m²-r, sigma=rD-am²=rL-av, eps=(av) mod 2. Use the same block widths and boundary definitions as the previous uniform proof: all pairs for even a; one triple followed by pairs for odd a. At each interior boundary b, N_b=floor(bv/L), S_b=bv-N_b L+eps. Start (N,S,c)=(0,0,0), end (r,0,sigma), interior slack c=eps. Then S is even in [0,L], consecutive blocks of width d satisfy d v+S_prev<=k L+S_next, and total point count is exactly r. Use cap G=4 or 5 and the original small remainder packing. It gives B<=b0*m+C with b0=2/(G-1), C=3 for G4 and 4 for G5. This is the actual sum of outgoing group sizes.

Write f=v/(m-1) and let k be any pair count, u=m-k. As before f-1<k<f+3 (including the last block) and k0=floor(3f/2) for the triple. Consider an unbounded band a>=A, m>=c*a, and, when specified, m<=d*a. Put alpha=c/(1+2c); for bounded bands beta=d/(1+2d), eta=1; for unbounded bands beta=1/2, eta=0. Then:
- r>=alpha*a*m+2alpha²*a. In fact D+2<=m/alpha and r>=am²/D=am²/(D+2)+2am²/(D(D+2)).
- f>2alpha*m. Since r<am²/D+1, f>2m²/D-1/(m-1)>=2alpha*m+4alpha²-1/(m-1), strictly above 2alpha*m for a>=15,c>=1.
- k>2alpha*m-1 and u>alpha*(a-2)-3. The second follows from k<f+3, f<=2m²/D, and m/D>=alpha.
- u<=beta*a+eta. First u<m-f+1<(a-2)m/D+1+1/(m-1). For m<=d*a, monotonicity in m gives (a-2)m/D<beta*a-4beta², and 4beta²>1/(m-1). For unbounded bands (a-2)m/D=a/2-1-(a-2)²/(2D), so u<a/2+1/(m-1). Since u and a are integers, m>=15 gives u<=a/2.

## Uniform sufficient gates

Let H=2G-2 and J=2G. The following bounds are sufficient for the original pair and triple gates:
1. (2alpha-b0)*m>=1+C (so every pair own count fits the previous outgoing groups and B<=m).
2. 2alpha*m-1>=H+2G-1 and alpha*(a-2)-3>=H/2-1. Strictness and integrality give k>=H+2G-1, u>=H/2. Thus H<=min(k,2u), k-H>=2G-1, 2<=k<m, and 2*G-1<=H+1.
3. Set U=beta*a+eta. It suffices that the following four expressions are nonnegative:
   S=(alpha*a-b0-1)*m+2alpha²*a-C-U²-(2G-1)*U-G²+G;
   P=(alpha*a-b0-H-1)*m+2alpha²*a-C-(H-1)*U+3H²/4;
   T=(3alpha*a-3b0-3-2J-2)*m+6alpha²*a-3C+J²+2J+2;
   R=(alpha*a-b0-4)*m+2alpha²*a-C+4.
   Indeed E=r-B-k=r-B-m+u, and the first two expressions lower-bound E-(u+G)²+G and E-H(m+u)+3H²/4 by monotonicity in u. The third gives 3(r-B-m)>=(2J+2)m-J²-2J-2; the fourth gives r-B>=4m-4. For the triple, m>=J+3, so the exact retained budget max(J(2m-J)+4,J(2(m-1)-J)+2(m-1)) is the second term, precisely (2J+2)m-J²-2J-2. Also r-B>=3m+2 and r-B>=k0. The head singleton condition holds by construction. Because f>2m/3 and 3(m-f)>=a-2, m<=k0 and 2k0<=3m-2. Thus all original numerical gates hold. If no outgoing group exists, the weaker terminal alternatives are automatically covered.

Each coefficient of m in the four expressions is nonnegative at a=A and increasing with a. Replace m by c*a to obtain a quadratic in a. Write a=A+x, x>=0. Every one of the three coefficients of each shifted quadratic is nonnegative for every band below. This establishes the bounds for ALL a,m in each band, without enumeration of (a,m). The linear guard conditions above follow at a=A,m=c*A and by monotonicity. The exact rational coefficient lists are in audit.json. UniformBands.lean formalizes this quadratic method and the numerical consequences (staged candidate, not yet checked). 

| A | lower m/a | upper m/a | G | newly covered finite formats |
|---:|---:|---:|---:|---:|
| 23 | 17/10 | 2/1 | 4 | 68 |
| 29 | 13/10 | 17/10 | 5 | 36 |
| 19 | 27/10 | unbounded | 4 | 23 |
| 21 | 7/4 | 2/1 | 4 | 10 |
| 17 | 11/2 | unbounded | 4 | 10 |
| 30 | 23/20 | 13/10 | 5 | 9 |
| 28 | 7/5 | 17/10 | 5 | 8 |
| 27 | 31/20 | 17/10 | 5 | 4 |
| 20 | 11/5 | unbounded | 4 | 4 |
| 18 | 71/20 | unbounded | 4 | 4 |
| 31 | 21/20 | 23/20 | 5 | 3 |
| 25 | 33/20 | 17/10 | 4 | 3 |
| 29 | 5/4 | 13/10 | 5 | 1 |

## Executed regression and coverage

The 13 band guard sets and all 52 shifted polynomials were checked using exact rational arithmetic in JavaScript. The source is the 495-code inventory codes.csv (blob 5c5f119243394230ab37d7a1c6bb5e4369043005). The 183 covered formats have individually regenerated literal fixed allocations; all 2303 block gate checks passed. An additional 8384 boundary/interior band regression points (315993 actual block checks, overlaps counted as tests) passed; this finite regression is independent of and does not replace the general inequalities. The compact schedules outside the bands are retained in remaining.csv, and the covered list is in covered.csv. No code in the active old verification root was changed. Existing checked 495-code theorem is retained as a backup until these generic bounds, actual count decoder, dispatch coverage and geometric endpoints are verified.

The reference verify.py reconstructs the rational coefficients from the table, and verifies the same sufficient linear/quadratic conditions and 495-code coverage. It is a reproduction script; the exact JavaScript regression described above was the executed check in this turn. No official checker acceptance claimed.
