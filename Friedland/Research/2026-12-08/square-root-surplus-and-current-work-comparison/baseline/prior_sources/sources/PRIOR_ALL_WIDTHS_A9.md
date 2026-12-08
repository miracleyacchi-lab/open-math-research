# All square widths for first dimension nine

2026-12-07. Computer-assisted mathematical proof using exact finite-field certificates and the previously proved universal width-two border. This closes the first-dimension-nine case of the original assigned square parent. It does not close all odd first dimensions and is not a claim of geometric Lean verification or literature priority.

## 1. Statement and exact count

For every integer \(m\ge9\), put

\[
R(m)=\left\lceil\frac{9m^2}{2m+7}\right\rceil.
\]

There are \(R(m)\) actual rank-one points in
\(\mathbb C^9\otimes\mathbb C^m\otimes\mathbb C^m\) whose full three-arm tangent spaces span the whole tensor space. Consequently the complex generic rank of this tensor format is \(R(m)\), and the precise bounded-factor predicate with factors in \(\operatorname{Fin}(18m^2+1)\) holds.

The five new critical seeds proved here are

\[
(m,R)=(12,42),(15,55),(18,68),(28,112),(41,170).
\]

Together with six already established seeds, these cover every width by exact width-two induction.

## 2. The new certificates use the literal equations

Split each long space into \(q\) two-dimensional heads and a common core of dimension \(h\), so \(m=2q+h\). In every head block choose nine pure points with an actual invertible first-factor basis \(X_b\), head coordinates \((1,t_i),(1,s_i)\), and arbitrary common-core tails. Add \(k=R-9q\) actual mixed points entirely in the common core.

The mixed points are fixed across all head blocks. The verifier constructs the complete matrix \(C\) of their first arms and both core long arms, in the common tensor space of dimension \(9h^2\). It computes the actual nullspace basis \(K\) of \(C\) over \(\mathbb F_{1009}\). No formula for the dimension of this nullspace is assumed. In particular the width-15 certificate uses ten mixed points, exceeding the first dimension nine.

For each head block the verifier builds the original three tangent arms of all nine pure points in local dimensions \((9,h+2,h+2)\). It adds the four mixed head arms for every one of the same mixed points. These are ordinary derivatives of rank-one tensors: first arms have coefficients \(y_jz_l\), second arms \(x_i z_l\), and third arms \(x_i y_j\).

Separate the local columns into core columns and border columns. There are

\[
B=9\big((h+2)^2-h^2\big)=36h+36
\]

border variables. Substitute the common core variable \(F=Kf\). Exact elimination gives full rank \(B\) in the border columns of every local block; the remaining rows are the actual Schur equations \(S_bf=0\). The same \(K\), hence the same coordinates \(f\), are used in all blocks. Their stack has full column rank in each of the following certificates.

| Width \(m\) | Critical \(R\) | \(h\) | \(q\) | \(k\) | Rank of \(C\) | \(\dim K\) | Each border rank | Stacked Schur rank | Critical slack |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 42 | 4 | 4 | 6 | 90 | 54 | 180 | 54 | 6 |
| 15 | 55 | 5 | 5 | 10 | 170 | 55 | 216 | 55 | 10 |
| 18 | 68 | 4 | 7 | 5 | 75 | 69 | 180 | 69 | 8 |
| 28 | 112 | 4 | 12 | 4 | 60 | 84 | 180 | 84 | 0 |
| 41 | 170 | 5 | 18 | 8 | 136 | 89 | 216 | 89 | 1 |

The slack is \(R(2m+7)-9m^2\), and is between zero and \(2m+6\) in each case, confirming the exact critical count independently of any rank assumption.

All five configurations passed on the first trial. All 46 local blocks have full border rank. The complete marks, pure factors, core matrix, core kernel, border responses, residual rows, reduced Schur rows, pivot data, and rank traces are retained in `certificates/*.json`. Corresponding `*_factors.txt` files contain all \(R\) actual global factor triples. Replaying the saved data reproduces every saved array and factor file exactly.

## 3. The same exported factors also pass all cross-head conditions

The preceding calculations determine the core and each diagonal head/core sector. Cross-head entries between different blocks must still be treated. This is a separate step, not an assumption that the local equations already equal the complete global matrix.

For every block define the actual operators

\[
L_b=X_b\operatorname{diag}(t_b)X_b^{-1},\qquad
M_b=X_b\operatorname{diag}(s_b)X_b^{-1}.
\]

The exact cross-head elimination lemma reduces the homogeneous cross-head system for each ordered pair \(b\ne c\) to invertibility of \([L_b,M_c]\). Equivalently one may work on dual first coordinates, transposing both operators; invertibility is unchanged. The other cross-head coefficients are then uniquely reconstructed. Mixed points have zero head coordinates, so no mixed core arm reintroduces these eliminated variables.

`verify_cross_heads.py` computed these matrices from the **same integer factors** saved by the local certificates. Every commutator was invertible modulo 1009:

| Width | Ordered head pairs | Nonzero determinants modulo 1009 |
|---:|---:|---:|
| 12 | 12 | 12 |
| 15 | 20 | 20 |
| 18 | 42 | 42 |
| 28 | 132 | 132 |
| 41 | 306 | 306 |
| Total | 512 | 512 |

Thus these five exported global factor systems themselves have full tangent rank over \(\mathbb F_{1009}\), by exact elimination of all conormal sectors. This conclusion does not require changing the factors to intersect additional generic opens. It also does not require a dense global Jacobian computation. Only the width-15 case was additionally checked by the independent original-Jacobian C++ implementation: its \(2025\)-row, \(2145\)-column matrix has rank \(2025\), on exactly the exported factors. The overmarked \(k=10>9\) case therefore has that extra independent check.

All coefficients in these five exported factor files are integers from zero to 1008. Since \(18m^2+1>1008\) at every listed width, the files already satisfy the required factor bound for their seed formats.

The local reduction and cross-head reconstruction used here are the actual-factor results in `../geometry/EXTENDED_CORE_BORDER_AND_SCHUR.md`, SHA256 `15b009f3049644919916e9e4f6f2f7e3e70d589a37f1d499857e7424b7f53caf`. The finite checks use the literal equations and their computed kernel, so they do not require the independent-mark dimension hypotheses used by some simplified formulas in that note.

## 4. Complete list of seeds and their sources

The exact width-two seed set is

\[
A_9=\{9,10,11,12,15,18,21,28,41,70,217\}.
\]

| Width | \(R(m)\) | Full-span input |
|---:|---:|---|
| 9 | 30 | Saved original full-Jacobian certificate, rank 729 modulo 1009 |
| 10 | 34 | Saved staged elimination of the original equations, final rank 900 modulo 1009 |
| 11 | 38 | Saved original full-Jacobian certificate, rank 1089 modulo 1009 |
| 12 | 42 | New actual-factor certificate in Sections 2–3 |
| 15 | 55 | New certificate, also independently checked on the full original matrix |
| 18 | 68 | New actual-factor certificate in Sections 2–3 |
| 21 | 81 | Previously proved auxiliary-arm theorem at a multiple of the first dimension |
| 28 | 112 | New actual-factor certificate in Sections 2–3 |
| 41 | 170 | New actual-factor certificate in Sections 2–3 |
| 70 | 300 | Saved actual Schur certificate: common core dimension 99, 33 blocks, stacked rank 99 modulo 1009; actual cross-head lift |
| 217 | 961 | Pinned uniform odd-grid theorem with \(d=7,g=31\) |

The exact paths and hashes of the inherited finite certificates are in `dependencies.json`; the small certificates themselves remain at their recorded locations in the encompassing audit bundle. For width 21, apply `../literature/AUXILIARY_ARM_LEMMA.md` with first dimension \(c=9\), \(q=9\), no additional first arms, and common core \(h=21-18=3\). Its exact conormal formula is

\[
9[3^2+9(2\cdot3-9+2)]_+=9[9-9]_+=0.
\]

Equivalently the superabundance inequality is the equality \(9(9+42-2)=21^2\). This proves the full tangent statement with \(cq=81\) points; no auxiliary points remain in this application.

For width 217, the source `UNIFORM_ODD_GRID_SOURCE.md` has exact Git blob `903041c9b891409b5763a54354e3908e60b0d61e`. It supplies the actual grid span at \(m=dg=7\cdot31\), \(r=g^2=961\), and

\[
9\cdot217^2=961(2\cdot217+7).
\]

The width-70 certificate is `../schur_checks/a9_nu1_p1009_coordinate.json`, SHA256 `c4f435dcc1529fe666cb3af09476036e01bf1c61588cdd75666e273389e6d15c`. It uses the same computed common core across its 33 blocks. Its nonzero local/core minor and the generic cross-head commutator opens coexist in the unrestricted actual-factor parameter space, as proved in the cited Schur note. No theorem asserting independence of arbitrary abstract residual planes is used.

## 5. Why precisely these seeds cover every width

Exact division gives

\[
R(m)=\left\lceil\frac{9m}{2}-\frac{63}{4}
+\frac{441}{4(2m+7)}\right\rceil.
\]

For each parity, \(R(m)-9\lfloor m/2\rfloor\) is a nonincreasing integer. The following complete interval description follows by the elementary inequalities defining a ceiling:

| Parity | Widths | \(R(m)-9\lfloor m/2\rfloor\) |
|---|---|---:|
| Even | 10 | −11 |
| Even | 12 through 16 | −12 |
| Even | 18 through 26 | −13 |
| Even | 28 through 68 | −14 |
| Even | Every even width from 70 | −15 |
| Odd | 9 | −6 |
| Odd | 11 through 13 | −7 |
| Odd | 15 through 19 | −8 |
| Odd | 21 through 39 | −9 |
| Odd | 41 through 215 | −10 |
| Odd | Every odd width from 217 | −11 |

In a row of fixed parity only widths of that parity are included. In particular no additional decrease occurs after 70 in the even parity, or after 217 in the odd parity: respectively the relevant exact inequalities are \(441\le3(2m+7)\) and \(441\le2m+7\).

The first width of each interval is exactly an element of \(A_9\). At every other width \(m\ge11\),

\[
R(m)=R(m-2)+9.
\]

The previously proved universal border theorem, exact Git blob `8a13ad2749218954d25d2368d71983664490c57e`, gives

\[
\operatorname{Border}(9,n,2,R(n),9)
\quad(n\ge9).
\]

Its numerical hypothesis is satisfied since

\[
\frac{9n^2}{2n+7}-\frac{9(2n-7)}4
=\frac{441}{4(2n+7)}>0.
\]

The exact gluing lemma combines the nonempty full-span open and the nonempty border open on the same old factors, and then corrects the old block after filling the border. Hence full span at \((n,R(n))\) implies full span at \((n+2,R(n)+9)\). Apply this at every nonseed width, starting from the proved seeds. This is induction through all integers \(m\ge9\), not extrapolation from a finite rank scan.

## 6. Generic rank and the exact bounded factors

The sum of \(r\) Segre tangent spaces has dimension at most \(r(9+2m-2)\). Full span at \(R(m)\), together with the standard dimension lower bound, proves that the generic rank is exactly \(R(m)\).

For the bounded-factor statement at an arbitrary width, put \(N=9m^2\). A full-rank literal Jacobian has a nonzero \(N\)-by-\(N\) minor, an integer polynomial in its factor entries of total degree at most \(2N\). Each individual variable therefore also has degree at most \(2N\). By the product-grid root bound, this polynomial is nonzero at some assignment of all entries from \(\{0,1,\ldots,2N\}\). The factors are thus fixed in \(\operatorname{Fin}(2N+1)=\operatorname{Fin}(18m^2+1)\) before the universally quantified target tensor. This is the exact assigned witness conclusion.

## 7. Reproduction and status

Run from the workspace or unpacked encompassing audit bundle:

```sh
OPENBLAS_NUM_THREADS=1 python -u odd_cont_20261207/nine_closure/verify_seeds.py
OPENBLAS_NUM_THREADS=1 python -u odd_cont_20261207/nine_closure/verify_seeds.py --replay
OPENBLAS_NUM_THREADS=1 python -u odd_cont_20261207/nine_closure/verify_cross_heads.py
```

The first run must report five successful critical seeds, zero rank retries, and 46 local blocks. The replay must reproduce all five saved certificates. The cross-head check must report 512 nonzero ordered commutators on those same factors at prime 1009. `results_p1009.json`, `failures_p1009.json`, `cross_head_results.json`, and the three logs record the executed results. The independent width-15 original-Jacobian check is recorded in `literal_m15_p1009.log` and is reproducible using the source pinned in `dependencies.json`.

The theorem is supported by exact computations and the stated geometric proofs. It is not a report of a full dense global matrix computation for all five formats, an official submission, a kernel-checked geometric theorem, or closure of the entire original assigned parent.
