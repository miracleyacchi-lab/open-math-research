# Banded conormal elimination with exact witnesses for seven and eight rows

**M.** A variable-window sufficient condition for the genuine critical tangent rank works for every $f=E-L>0$, including $f\ge L$. It tracks the actual live solution space across arbitrarily many adjacent contacts. The choice of bandwidth alone is not asserted sufficient.

**C.** The application verifies every strict tuple
$$
 a\in\{7,8\},\quad a\le b\le77,\quad L<c<(a-1)(b-1),\quad E>2b .
$$
Consequently the archived short, diagonal and second-width cases complete these two first axes through width 77. The separate upper-boundary theorem may be adjoined. These conclusions do not extrapolate finite ranks. References at 770ee67351d44ac9d36489d8f7579c205863e9e1 under Friedland/Workstreams/RECT-H3 include 2026-12-16/full-second-width-and-small-axis-closure/PROOF.md and its cited short and diagonal results.

## 1. The variable-window lemma

Let $L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ f=E-L>0$; then $cf\le (r-c)L$. Over a field take $r$ ordered pairs $X_i,Y_i$, indexed from zero, with linearly independent products. Let $N$ be a matrix of $E$ basis columns of the forms vanishing on these products, using row-major pair coordinates. Write $C(i)$ for both contractions of those forms by the pair factors. If the first coordinate of each factor is one, we can omit the first entry of either contraction: it is determined by the other entries and radial vanishing. Take both omissions, leaving $L$ rows. Assume $C(i)$ has kernel dimension $f$ for $0\le i<c$; let $K_i$ be an $E\times f$ matrix of basis columns.

Choose third factors at these first $c$ pairs to be the coordinate basis. A trilinear conormal, i.e. a functional killing the literal sum of affine rank-one tangents, then has $c$ slices $s_i=K_i u_i$ in the coordinates of $N$. This includes all radial equations on all $r$ pairs. The remaining equations, for a third vector with coefficients $\lambda_{ji}$ at label $c+j$, are precisely
$$
                         C(c+j)\sum_i\lambda_{ji}s_i=0 .       \tag{1}
$$
These are actual contractions, not independent substitute rows.

Take $n=\lceil cf/L\rceil$ and an integer padding $\ell\ge0$. At step $0\le j<n$ choose arbitrary nonzero coefficients on
$$
         l_j\le i<h_j,\quad l_j=\max(0,\lfloor(jL-\ell)/f\rfloor),
          \quad h_j=\min(c,\lceil((j+1)L+\ell)/f\rceil)
$$
and zero elsewhere. Equivalently $[if,(i+1)f)$ meets $[jL-\ell,(j+1)L+\ell)$. Use any nonzero vectors on the remaining $r-c-n$ labels, whose extra equations we may drop. Other monotone windows work too, provided every index is introduced before retiring and all needed equations are included. We use $h_{-1}=0$, $l_n=c$.

**Invariant.** Before step $j$, the entire solution space on introduced indices $i<h_{j-1}$ has a basis of size $d$. For the live indices $l_j\le i<h_{j-1}$ store only their slice maps $A_i:\mathbb F^d\to\mathbb F^E$ in this common parametrization. Initially there are no indices and $d=0$. The map to the live slices need **not** be injective: the parameter count includes all hidden coordinates.

Adjoin $h_j-h_{j-1}$ fresh slices with their independent $f$ coordinates as new blocks. The resulting dimension before imposing (1) is $D=d+(h_j-h_{j-1})f$. Form $V$ of size $E\times D$ by putting $\sum_{i=l_j}^{h_{j-1}-1}\lambda_{ji} A_i$ in the first $d$ columns and the fresh $\lambda_{ji} K_i$ successively after it. Compute a kernel basis $B$ of $C(c+j)V$. The full solution space including this equation block is now parametrized injectively by the columns of $B$ in the **full** previous-plus-fresh coordinates. Store the maps for $l_{j+1}\le i<h_j$: for old slices use $A_i$ times the first $d$ rows of $B$, and for new ones $K_i$ times their respective $f$-row blocks. Set $d$ to the number of columns of $B$, without compressing or quotienting by any zero images of the live maps.

This proves the invariant inductively because all retired slices have zero coefficients in later equations. In particular any nonzero hidden solution remains part of the full parameter space; it cannot falsely disappear at retirement. Since $h_{n-1}=c$, terminal nullity zero proves injectivity of the entire $cf$-column conormal system. At any intermediate point a necessary condition for success using these $n$ blocks is $d+(c-h_j)f\le(n-j-1)L$. Aborting an attempt that fails this inequality does not certify a defect. Unlike a one-slice continuation, several live slices may cross a boundary, and no assumption $f<L$ is used.

## 2. Exact certificate format

The code quick.cpp uses $\mathbf F_{1009}$. Each record in seven.log or eight.log specifies eight integers:
$$
       a,\ b,\ c,\ E,\ \text{seed},\ \ell,\ \max D,\ cf .
$$
Start at the seed; before each output replace $z$ by $48271z\bmod2147483647$. At each pair set both first coordinates to one, fill the other first-factor entries then the other second-factor entries by the next outputs modulo 1009. After all pairs, traverse the windows in increasing $j$ and the live indices within each window in increasing $i$, taking the next output modulo 1008 plus one as each $\lambda_{ji}$. Thus the compact data specify all factors exactly; the seed is not a probability estimate.

The kernel routine uses forward echelon elimination and backward substitution with one basis vector per free column. At pivot $j$, only the row suffix starting at $j$ needs to be swapped: earlier pivot entries of remaining rows have been eliminated conceptually, and every earlier nonpivot column was zero in those rows modulo 1009. The implementation does not read discarded entries when solving. It normalizes pivot-row suffixes and reduces all outputs. The prime-field inverse table follows from the Euclidean remainder recurrence. Integer accumulation is delayed only in sums of products of reduced residues. Every dimension and every factor in the count of accumulated terms is bounded by 3000, so the unsigned 32-bit bound $(3000+2)1009^2<2^{32}$ suffices, including elimination and reverse substitution. The recurrence for the seed uses 64-bit integers. Neither tolerance tests nor floating-point rank decisions occur.

## 3. Exhaustiveness and projection

For fixed $a,b,E$ put $r=ab-E$. The critical ceiling condition is equivalent to
$$
         \frac{(r-1)L}{E+1}< c\le\frac{rL}E .
$$
As $c>L$ implies $E<ab/2$, the loops in target.py contain every relevant interval; they emit only its largest admissible integer $c$. For every smaller admissible $c'$ in the same interval choose a surjective projection of the third factor onto dimension $c'$. It maps each tangent sum onto the corresponding sum for the projected factors, since third-factor velocities still range freely. One can take the projection general in characteristic zero to avoid zero projected factors. The same $r$ is the critical rank throughout the interval.

A successful conormal calculation over the prime field proves the existence of a full maximal minor of the literal tangent matrix there. Lifting the integer representatives of the factors gives a nonzero characteristic-zero determinant. Existence therefore implies generic full rank. For each projected dimension as well, a nonzero literal minor has integer coefficients and degree at most $2abc'$; coordinatewise interpolation gives the required bounded integer-grid witness.

The independent coverage.py enumerates all $c$ directly, reconstructs the expected maximum and interval multiplicities without the interval formula, and checks the entire log index. It also constructs the full raw tangent matrices, including all factor directions and without Gale compression, for $(7,7,17)$, $(7,8,15)$ and $(8,8,15)$. These represent $f<L$, $f=L$ and $f>L$, with ranks $833,840,960$ respectively. They check the coordinate and window conventions; the other certificates rely on the general lemma above.


## 4. Replay, size and scope

Regenerate the records locally with C++17 (GNU C++) and Python 3 with NumPy, without disabling Python assertions. For example, run from a copy of this directory:

~~~sh
python3 -B target.py > targets.txt
g++ -std=c++17 -O3 -march=native quick.cpp -o quick
awk '$1==7' targets.txt | ./quick > seven.check
awk '$1==8' targets.txt | ./quick > eight.check
cmp seven.log seven.check
cmp eight.log eight.check
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B coverage.py seven.check eight.check > coverage.check
cmp coverage.log coverage.check
~~~

For a single attempt let $P_*=\max D$, and $H_*=\max_j(h_j-l_j)$. A loose arithmetic bound is
$$
 O\big((ab)^3+r\,abE+cE^3+
         n[H_* E(P_*+1)^2+LEP_*+(L+P_*)^3]\big)
$$
field operations: pair nullspace, computing the contractions, first-slice kernels, then live updates, matrix products and local kernels. The storage is
$O((ab)^2+H_* E(P_*+1)+(L+P_*)^2+c)$ field or index words. One need not materialize the full $cf$-column system in the certificate generator. The Python raw checks construct full tangent matrices only on their three listed examples.

The two certificate generations were run as separate single-core processes, at most two cores total. Their observed elapsed times were 338.830 and 652.652 seconds respectively; timings are machine-specific and not part of a certificate.

| $a$ | Maximal-$c$ certificates | Distinct strict triples | Largest $P_*$ on success | Sum of $cf$ | Seeds 1 / 2 / 3 |
|---|---:|---:|---:|---:|---:|
| 7 | 3,937 | 4,833 | 350 | 32,098,974 | 3,586 / 349 / 2 |
| 8 | 5,117 | 6,577 | 472 | 51,574,378 | 4,641 / 437 / 39 |

In total 9,054 exact certificates cover 11,410 strict triples. Among the maximal cases 1,409 have $f<L$, 140 have $f=L$, and 7,505 have $f>L$. All ranks used in these counts are computed on precisely specified factors. The independent index and literal checks are recorded in coverage.log.

**O.** No statement that a fixed padding or a generic choice of coefficients must succeed is needed or proved. The finite application alone makes no assertion for $b>77$ or other first axes.

