# AOP: independent mixed-sign first-order repair certificate

Scope: the single vector-space shape \((3,3,4,4)\), at 13 and 14 points. This is an integer/finite-field certificate, not a general AOP theorem, a novelty claim, or a Lean result. Indices are zero-based. Baseline: AOP branch `research/aop-global-20261229`, CP0750, commit `4eea452d770d5cd52fc29847ee5d939fe6123307`. A prior Dreamer proposed the split, point sequence, and first-order test. For the induction setup see Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, §3 ([arXiv:math/0607191](https://arxiv.org/abs/math/0607191)).

## Replay

Run `node replay.cjs > replay.recomputed.json`; compare to `replay.json` byte-for-byte. `replay.json` lists all 14 points, all 144 row tuples (last axis fastest), tangent-block column labels, the pivot rows and columns, left-null and right-kernel bases, and selected full-size minor coordinates. The 13-point case takes the initial 143 columns. The script constructs each tangent matrix both by evaluating the product at each row and by expanding tensor outer products; entries are compared as integers. The separately evaluated derivative is checked against \(J(1)-J(0)\). RREF and incremental column elimination give independent modular ranks. The explicit quotient, block rank, and determinant witnesses cross-check one another.

## Special upper bound

Each selected set of eleven columns spans the affine tangent: one radial column, and the variations in each factor obtained by replacing that factor by standard basis vectors with one omitted pivot coordinate. The omitted coordinate in the factor itself is 1, so it can be recovered by linear combination. Initially, points \(0,\dots,3\) have first factors in \(U=\langle e_0\rangle\), and the other points have them in \(V=\langle e_1,e_2\rangle\). Every column of \(A=J(0)\) is supported entirely on either the left \(48\)-row block or the right \(96\)-row block. At most \(4(1+2+3+3)+(r-4)=r+32\) columns can contribute on the left. Hence \(\mathrm{rank}(A)\le141\) at \(r=13\) and \(\le142\) at \(r=14\). The indicated integer minors of \(A\) have residues 800 and 388 modulo 1009; these upper bounds are attained in characteristic zero as well as in \(\mathbb F_{1009}\).

## One-point motion

Add \(t e_0\) to the first factor of point 4. Then \(J(t)=A+tD\). The induced map is \(Q:\ker A\to\operatorname{coker} A,\ v\mapsto[Dv]\). If \(k=\operatorname{rank}A\), then
\[
\operatorname{rank}\begin{pmatrix}A&D\\0&A\end{pmatrix}=2k+\operatorname{rank}Q.
\]
Project the image of the block matrix onto the second component: its image is \(\operatorname{im}A\), and its kernel in the first component is \(\operatorname{im}A+D(\ker A)\). The modular ranks of the block matrices are 284 and 286. The explicit quotient matrices are \(3\times2\) and \(2\times12\), with first \(2\times2\) minors 443 and 543. Rank of an integer matrix can only decrease modulo 1009; with the already justified characteristic-zero rank of \(A\), the block computation proves \(\operatorname{rank}Q=2\) over characteristic zero. This is maximal in each case. The replay also obtains rank 2 for each individual right-point motion.

## Exact full-size minors and the negative control

The selected pivot-extension determinants are \(c_r t^2\), with \(c_{13}=170\bmod1009\) and \(c_{14}=145\bmod1009\). This power is an integer structural fact. Columns of \(A\) have exclusive left/right support; \(D\) is supported only on left rows of right columns. Thus every contributing determinant term uses exactly “selected left rows minus selected left columns” entries of \(tD\), here two. The replay cross-checks the coefficient via an invertible pivot block and the first-order \(2\times2\) Schur matrix in \(\mathbb F_{1009}[t]/(t^3)\). The original upper-left full-size minors give residues 256 and 784 at \(t=1\); they are actually of degree **three**, and their specialized ranks are 140 and 141, respectively. They certify the final ranks but are not the order-two witness.

For uniform motion of every right point, the change \(e_1\mapsto e_1+t e_0\) moves the whole configuration by a global basis change. At each left point, subtract \(t\) times its radial column from the transformed first-factor \(e_1\) column to restore the chosen chart. The replay verifies the integer equality \(D_{\rm all}=LA+AR\) for \(L=E_{01}\otimes I\) and this indicated domain change \(R\). Therefore the quotient derivative vanishes over every field, and the replay checks the sum of all individual quotient matrices is precisely zero.

## Consequence and limit

The full-size minor evaluates nonzero at \(t=1\) (indeed at all \(t\ne0\) in characteristic zero). This gives affine tangent ranks 143 and 144, respectively. Independence at 13 gives independence for every prefix of tangent blocks, and spanning at 14 persists as more points are added. Terracini therefore yields expected secant dimensions at every rank of this *single shape*. The exact same-sign arithmetic screen checks every axis, ordered split, and point allocation: zero at 13 points, ten at 14. The two controls are regression tests for a general mixed-sign repair criterion; no inference to arbitrary shapes is made.

