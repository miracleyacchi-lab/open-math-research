# Three literal cross-tile certificates

2026-12-08 JST. These are focused exact base controls for the general
cross-tile argument. They are explicit certificates, with no claim of
a new general theorem or a discovery by parameter search.

Let `dim A=3`, with basis `e_1,e_2,e_3`, and let B and C have the
displayed coordinate bases. A marked P pair `(a,b)` supplies all
columns `a tensor b tensor c_l`. A marked Q pair `(a,c)` supplies all
columns `a tensor b_l tensor c`. An A-only probe `(b,c)` supplies
the three columns `e_i tensor b tensor c`.

In every case there are three actual P pairs and three actual Q
pairs. Set

```
u_1=e_1+e_2,  u_2=e_2+e_3,  u_3=e_1+e_3.
```

All factors below are integer vectors, with coordinates 0 or 1
except for a single coordinate 2 in the 3-by-2 probe. There is no
random seed and no coefficient search.

## 1. Dimensions (A,B,C)=(3,3,3)

Use

```
P_i=(e_i,b_i),     Q_i=(u_i,c_i),       i=1,2,3,

probes:
(b_1+b_2, c_1+c_2),
(b_2+b_3, c_2+c_3),
(b_1+b_3, c_1+c_3).
```

The literal square matrix has 9 C-arm columns, 9 B-arm columns,
and 9 probe columns. In the lexicographic tensor basis, with the
column order stated in `verify_cross.py`, its exact determinant is
**-1**. The ranks after 0, 1, 2, and 3 whole probes are respectively
**18, 21, 24, and 27**.

Here is also a hand elimination in the conormal. Let
`F(b,c)=(F_1(b,c),F_2(b,c),F_3(b,c))` denote its A-coordinate
evaluations. After annihilating all P and Q arms, its possible
coordinate values are precisely:

| B vector | C vector | F value |
|---|---|---|
| b_1 | c_1 | (0,0,x_11) |
| b_2 | c_1 | (0,0,x_21) |
| b_3 | c_1 | (x_31,-x_31,0) |
| b_1 | c_2 | (0,x_12,-x_12) |
| b_2 | c_2 | (x_22,0,0) |
| b_3 | c_2 | (x_32,0,0) |
| b_1 | c_3 | (0,x_13,0) |
| b_2 | c_3 | (x_23,0,-x_23) |
| b_3 | c_3 | (0,x_33,0) |

Thus the arm conormal has dimension 9. The three probes evaluate to

```
(x_22,                 x_12,                 x_11+x_21-x_12),
(x_22+x_32+x_23,       x_33,                 -x_23),
(x_31,                 -x_31+x_13+x_33,     x_11).
```

Setting them to zero successively forces all nine variables to zero.
The nine probe equations on this conormal are independent, so every
initial sequence of whole probes gains exactly three ranks. The
full matrix determinant also certifies every individual-column prefix.

## 2. Dimensions (A,B,C)=(3,3,2)

Use

```
P_i=(e_i,b_i),                 i=1,2,3,
Q_1=(u_1,c_1),
Q_2=(u_2,c_2),
Q_3=(u_3,c_1+c_2),
probe=(b_1+b_2+b_3,c_1+2c_2).
```

The 6 C arms and 9 B arms have exact rank **15**. Adding the one
probe gives a literal 18-by-18 matrix of exact determinant **-4**,
so the probe-prefix ranks are **15,18**.

After the P and Q equations, a conormal is uniquely parameterized
by t_1,t_2,t_3 as follows:

| B vector | F at c_1 | F at c_2 |
|---|---|---|
| b_1 | (0,0,-t_1) | (0,-t_1,t_1) |
| b_2 | (0,0,-t_2) | (t_2,0,0) |
| b_3 | (t_3,-t_3,0) | (-t_3,0,0) |

The probe is

\[
\begin{pmatrix}0&2&-1\\-2&0&-1\\1&-1&0\end{pmatrix}
\begin{pmatrix}t_1\\t_2\\t_3\end{pmatrix}
=
\begin{pmatrix}2t_2-t_3\\-2t_1-t_3\\t_1-t_2\end{pmatrix}.
\]

The displayed coefficient matrix has determinant -4, so it kills
the entire three-dimensional conormal over Q and over C.

## 3. Dimensions (A,B,C)=(3,2,2)

Use

```
P_1=(e_1,b_1),
P_2=(e_2,b_2),
P_3=(e_3,b_1+b_2),
Q_1=(u_1,c_1),
Q_2=(u_2,c_2),
Q_3=(u_3,c_1+c_2).
```

No probes are needed. The 6 C arms and 6 B arms form a literal
12-by-12 matrix with exact determinant **-1**, of rank **12**.

After the P equations, write the three A-coordinate forms as

```
F_1=b_2^* tensor alpha,
F_2=b_1^* tensor beta,
F_3=(b_1^*-b_2^*) tensor gamma,
```

where alpha,beta,gamma are forms on C. Put
`alpha_i=alpha(c_i)` and similarly for beta and gamma.
The two B directions of Q_1 force `beta_1=alpha_1=0`.
Those of Q_2 force `beta_2+gamma_2=0` and `-gamma_2=0`.
Those of Q_3 then force `gamma_1+gamma_2=0` and
`alpha_1+alpha_2-gamma_1-gamma_2=0`. All six parameters vanish.

## 4. Exact verification and prefix convention

`verify_cross.py` builds every column as its literal outer product
from the listed factors. Rows are indexed lexicographically by
`(A_index,B_index,C_index)`. Columns run through all P C-arms,
then all Q B-arms, then the probes; the free factor in each family
runs through its coordinate basis.

The script computes the full determinant over the integers using
Bareiss elimination. It also independently computes over Q the
rank of every column prefix, including the empty prefix, using
exact row reduction. The resulting prefix ranks are 0,1,...,n
in each n-by-n system. Group and probe-prefix ranks are saved
separately. Since the complete columns are independent, the same
prefix-independence conclusion also holds after any reordering.

`CROSS_VERIFICATION.json` contains all actual factors, full small
integer matrices, column labels, exact determinants, and prefix
ranks. Running

```bash
python3 verify_cross.py
```

reproduces it. The only non-standard dependency is SymPy; the
observed version was 1.14.0. No modular computations or large-format
tests are needed for these three certificates.
