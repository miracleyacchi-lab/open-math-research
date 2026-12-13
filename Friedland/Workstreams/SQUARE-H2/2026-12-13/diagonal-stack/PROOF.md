# One specialization for each of the 107 square formats

The target and the order of the 107 pairs are those of [CompleteCoverage](../complete-coverage/CompleteCoverage.lean). This reuses the original dimensions and seeds from the [25 coordinate cases](../coordinate-core-torus-unification/audit.json), [24 first-axis cases](../first-axis-core-packet-unification/audit.json) and [58 retained cases](../literal-anchor-packet-unification/audit.json). The construction below uses a single first-axis rule for all three sets. Every computation takes place in the prime field of order 1009.

## The factors

For each row $(a,m,h,s)$ of [inputs.json](inputs.json) define
$$
 q=(m-h)/2,\quad r=\lceil am^2/(a+2m-2)\rceil,\quad k=r-aq.
$$
There are $q$ private planes on each of the two long axes, and a common core of dimension $h$ on each. The $k$ common points are $(e_t,Y_t,Z_t)$ with support in both cores. At each private head there are $a$ points on its two planes and both cores. The point count is $aq+k=r$.

The generator in [verify107.py](verify107.py) starts at the recorded seed $s$, advances by $s\gets(1664525s+1013904223)\bmod 2^{32}$ and takes $\lfloor s/256\rfloor\bmod 1009$. It reads the two $k$ by $h$ arrays, then consecutive private templates with one row per point, first $a$ entries followed by two lists of length $2+h$. All arrays use row-major order. Define
$$
 d=a(a-2h-2)+4k,\quad N=ah^2-k(a+2h-2),\quad L=\lceil(h^2-k)/d\rceil.
$$
Use just $L$ templates cyclically, starting with template 0. From a separate generator starting at 173 read a $q$ by $a$ array, reducing each returned value modulo 1008 and adding 1. Call this $w$. In private head $b$ multiply coordinate $i$ of every private first vector by $w_{bi}$. All marks and all long vectors stay fixed.

## Why the computation is enough

In first-axis slice $i$ of the core the mixed first arms impose $F_i(Y_t,Z_t)=0$ for all $t$. When $i<k$ the two mixed long arms also impose $F_i(Y_i,-)=F_i(-,Z_i)=0$. Reduce these equations independently in each slice, and let $K_i$ be a basis matrix of its kernel. The checker computes the reduced echelon form and uses one free vector for each nonpivot column. The free coordinates form an identity matrix, and pivot coordinates are uniquely determined. The dimensions checked are $h^2-k$ for $i\ge k$ and $h^2-k-2(h-1)$ otherwise. Thus $K=\bigoplus K_i$ has $N$ columns.

Consider the local derivative equations on private cells together with the core restricted to $K$. The private variables occupy $B=4a(h+1)$ columns. The checker constructs every row directly from the three products $YZ,XZ,XY$ with the appropriate free coordinate fixed. For a mixed point it adds both private coordinates of each long arm. In every template elimination finds $B$ independent private columns. The remaining rows have zero private part and yield a row basis $S_j$ of rank $d$ on the core.

Let $W_b$ multiply all coordinates of slice $i$ by $w_{bi}$. For a scaled private point, its first-arm equation at coordinate $i$ is unchanged. Multiplying this equation by $w_{bi}$ makes it the template equation on the transformed unknowns $W_b F$. Both long-arm equations already have that form. The private arms at mark $t$ require multiplication by $w_{bt}$. Consequently the template equations apply to $W_b F$ with the same weight on the private border and on the core. On the basis $K$ the action is the diagonal matrix $D_b$ repeating $w_{bi}$ exactly $\dim K_i$ times.

The final **single** matrix for a format is
$$
  \begin{bmatrix}S_0D_0\\S_{1\bmod L}D_1\\ \vdots \\ S_{(q-1)\bmod L}D_{q-1}\end{bmatrix}.
$$
Its rank is $N$ in each case. This forces the common unknown to vanish. Injectivity on the private border and nonzero multipliers then force each private unknown to vanish. The proof uses the actual matrices at the displayed nonzero weights, with no limiting argument. The earlier [common parameter argument](../literal-parameter-glue/LiteralParameterGlue.lean) gives the cross-head opens, complex specialization, and the required integer-grid witnesses. It does not require every cross-head determinant to be nonzero at the modular specialization.

## Status and reproduction

Run `python3 Friedland/Workstreams/SQUARE-H2/2026-12-13/diagonal-stack/verify107.py` from the repository root using NumPy. An optimized Python invocation that disables assertions is rejected. All arithmetic uses signed integers reduced at each elimination step. Products in the slice contractions have at most three bounded factors and the routine checks a conservative bound before computing them. A full run returned `ALL_OK 107 heads 2273 templates 283 columns 30778`. The rank test is separate in each format. No argument adds the ranks of unrelated matrices.

[Diagonal.lean](Diagonal.lean) proves the scaling identity, the transfer of a solution into the template equations, elimination by a spanning core matrix and the implication to a bounded witness. [StackEnd.lean](StackEnd.lean) retains the original ordering. The Lean premise `Entries` asks for the 107 data sets and their checked certificates. The numerical computations above are a reproducible mathematical check. Lean does not consume their output. For the verified scope and build procedure see [the integration record](../even-and-geometry/PROOF.md).

## Smaller independent reconstruction of all 283 templates

[slices.py](slices.py) also ran the [slice quotient](../first-factor-slice-elimination/PROOF.md) of revision 502a7b4c80b28bd61261d5b0656fa31b679aa3ba on all 107 formats, with the very same seeds, marks, first-factor multipliers and template counts as above. It tests that each matrix of private first factors is invertible and projects along one nonzero private coordinate of each of the two long factors. This solves the own long-arm equations exactly. In each slice the only remaining private entries lie in the surviving private row and column, of size $2h+1$ in total. The $a-1$ other first-arm equations eliminate as many of these as possible. The four private equations of each mixed mark then eliminate the remaining $E=a\max(0,2h+2-a)$ variables across all slices. The checker verifies the pivots and the residual row counts. Thus when the original core is zero, all private entries are zero. Its residual rows are necessary equations on the very same core coordinates. The diagonal argument works directly with these rows.

The second program builds the common kernel using Kronecker products, applies this different reduction to every template, and checks the resulting full matrix from the last column to the first. Run it from the repository root with the same options as verify107.py. Output was `ALL_OK 107 maxima 920 19 39 1250 columns 30778`. These maxima count the original border columns, the new per-slice private columns, the coupled private columns, and the **unchanged** number of common columns. They do not measure execution time or Lean memory. The two programs share the case table. No assertion of identical row bases is needed. Both prove full rank for each specialization by exact computation outside Lean.

## Explicit Lean factors for every specialization

[SeedData.lean](SeedData.lean) records all 107 profiles in coverage order. It specifies every coordinate of the unscaled factors and the integer diagonal multipliers from the seed and template index. The first k mixed points have first factors equal to the corresponding basis vectors. The two marked long arrays precede the private templates in the same integer stream. The scale array uses its own seed 173. [check_table.py](check_table.py) reads the actual Lean profile declarations and checks all seven fields of every row, including the number of templates and the offsets. It found 132,058 draws in total. Run it in the repository root with the same options as verify107.py. The table check does not execute Lean. The Lean declarations and their axiom audit passed strict checking. In particular, alignment, nonzero multipliers, marked coordinates, and the implication from the remaining linear-algebra certificates are checked. The linear algebra in Frozen.Remaining still requires proof.

## All 107 stacks with polynomial mixed marks

[polynomial.py](polynomial.py) extends the [polynomial kernel construction](../polynomial-mark-kernels/PROOF.md) from five sample stack calculations to all 107 profiles. This is an alternative to the mixed marks in Frozen. Keep the same private templates by skipping the first $2kh$ draws and retain the multipliers from seed 173. With $s=h-1$ and $t_i=11^i$ in the field of order 1009, take long factors $(t_i^u)_u$ and $(t_i^{sv})_v$. Both node lists are tested for distinctness.

On an unmarked slice the substitution $y_u z_v\mapsto T^{u+sv}$ has the $s$ adjacent collision differences as kernel basis. Lift all shifts of the product of the $k$ linear factors within degree $sh$. On a marked slice take products of $y_{u+1}-t_i y_u$ and $z_{v+1}-t_i^s z_v$. Triangularity gives a basis after the own-arm constraints. At all other nodes both removed factors are nonzero. The monomial indices $u+sv$ enumerate $0$ through $s^2-1$ once, so shifts of the product omitting node $i$ give a basis. This supplies spanning and independence without reducing the core equations. The program also checks annihilation.

The smaller slice elimination proves border injectivity and computes necessary residual equations. The full diagonal stack test passed in every case with scale seed 173, for a total of 30,778 columns. Run `python3 -B Friedland/Workstreams/SQUARE-H2/2026-12-13/diagonal-stack/polynomial.py` at the repository root. The mixed marks here differ from those in SeedData.lean. This result is not used to certify the randomized marks there.
