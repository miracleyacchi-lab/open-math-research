# All inherited overflow degrees at the sparse interpolation nodes

2026-12-08. This is a characteristic-zero calculation for the actual radial
functional. It extends, rather than replaces, the first-two-overflow identity
in the frozen source `continuation/boundary/sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md`
(Git blob `02fe959a108b774e65d0322438464e2f3eaacc64`). The literal equations are
those of `continuation/boundary/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`
(Git blob `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`).

## 1. Definition of the actual functional

Let

\[
a=2s+1,\qquad s\ge4,\qquad Q_a(T)=T^a+T-1.
\]

Use all roots of \(Q_a\) as nodes. They are nonzero and have distinct squares.
Indeed, a repeated root would satisfy both \(aT^{a-1}+1=0\) and
\(T=a/(a-1)>0\), which is impossible. For odd \(a\),
\(Q_a(T)+Q_a(-T)=-2\), excluding opposite roots.

Fix one node \(t\), and let \(P_t(X)=Q_a(X)/(X-t)\). The formal low-degree
functional from the pinned source is

\[
L_t(X^d)=
\begin{cases}
1,&d=0,\\
-t,&d=1,\\
0,&2\le d\le s,\\
(-1)^{d-s-1}t^d,&d\ge s+1.
\end{cases}
\]

The **actual** functional of the evaluations at the other \(a-1\) nodes is

\[
\ell_t(f)=L_t(\operatorname{rem}_{P_t}f).
\tag{1}
\]

In particular, formal high-degree values cannot be substituted without
performing this remainder operation. Below, every identity is in
\(\mathbb Q[t]/(t^a+t-1)\), so it holds at every node simultaneously.

## 2. Exact high moments

Write \(m_d=\ell_t(X^d)\). The low moments agree with \(L_t\) through
\(d=a-2\). At the next degree the pinned first-overflow formula gives

\[
m_{a-1}=-1-\mathbf1_{s\text{ even}}t^{a-1}.
\tag{2}
\]

Every other node is a root of \(Q_a\); hence the actual functional obeys

\[
m_{a+n}=m_n-m_{n+1} \qquad(n\ge0).
\tag{3}
\]

Consequently the only further nonzero moments needed by any pair of inherited
reserved tails are

\[
m_a=1+t,\qquad m_{a+1}=-t,\qquad
m_{a+n}=0\quad(2\le n\le s-3).
\tag{4}
\]

The range in (4) ends at degree \(3s-2\), the maximum product degree of the
inherited tails. No assertion about moments beyond the required range is
being substituted for their actual values.

## 3. Closed response formula

Let

\[
p=s+1+b,\quad 0\le b\le s-2,\quad 3\le L\le s+1,
\quad N=p+L-2,
\]

and put

\[
c(b,L)=\left\lfloor\frac{L+(b\bmod2)}2\right\rfloor-1.
\]

With \(D_t f(X)=(f(X)-f(t))/(X-t)\), the exact response is

\[
\boxed{\ell_t(D_tX^p D_tX^L)=
\begin{cases}
c(b,L)t^N,&N\le a-2,\\[2pt]
\bigl(c(b,L)-\mathbf1_{s\text{ odd}}\bigr)t^{a-1}-1,&N=a-1,\\[2pt]
\left(\lfloor s/2\rfloor-\lfloor b/2\rfloor\right)t^N,&N\ge a.
\end{cases}}
\tag{5}
\]

The last coefficient is positive: \(b\le s-2\). For the first line,
\(c(b,L)>0\) whenever \(L\ge4\); when \(L=3\), it is positive exactly when
\(b\) is odd. The middle coefficient may be zero, but the constant term is
always \(-1\); this column must not be deleted.

### Proof of the last line

The product has expansion

\[
D_tX^pD_tX^L=\sum_{d=0}^{N} C_d t^{N-d}X^d,
\]

where \(C_d\) counts the pairs \((u,v)\) with
\(0\le u<p,0\le v<L,u+v=d\). Since \(p\ge L\), this is the usual
increasing, constant, decreasing sequence. At every \(d\ge a-1\) it is
on the decreasing part:

\[
C_d=N-d+1.
\]

The formal functional gives \(c(b,L)t^N\), by the finite alternating sum
already proved in the pinned source. Set \(r=N-a\ge0\). The contribution
of the formal moments with \(d\ge a-1\) is

\[
(-1)^{s-1}\left\lceil\frac{r+2}{2}\right\rceil t^N.
\tag{6}
\]

By (2)--(4), their actual contribution is

\[
\begin{aligned}
&-(r+2)t^{r+1}
-\mathbf1_{s\text{ even}}(r+2)t^N
+(r+1)t^r(1+t)-rt^r\\
&\hspace{12pt}=\bigl(1-\mathbf1_{s\text{ even}}(r+2)\bigr)t^N,
\end{aligned}
\tag{7}
\]

where \(t^a=1-t\) was used. For \(r=0\), the last term of the first
line is zero, so the calculation also covers the first high overflow.
Subtracting (6) and adding (7) changes the formal coefficient to

\[
\begin{cases}
c(b,L)-\lfloor r/2\rfloor,&s\text{ even},\\
c(b,L)-\lceil r/2\rceil,&s\text{ odd}.
\end{cases}
\]

Substituting \(r=b+L-s-2\) and separating the parity of \(b\) reduces
both expressions to \(\lfloor s/2\rfloor-\lfloor b/2\rfloor\), proving
the last line of (5). The first two lines follow directly from the low
moments and (2).

## 4. Conversion to the literal mixed-head columns

For a reserved-reserved tensor with first covector \(\alpha\), the actual
starred radial relation is

\[
q_i(*)=t_i^{-3}p_i(*)+
\alpha_i t_i^{-3}\ell_{t_i}(D_{t_i}X^pD_{t_i}X^L).
\]

After \(p_i(*)=t_i^3v_i\), the inhomogeneous column is therefore

\[
\begin{bmatrix}0\\0\\X\operatorname{diag}(f)\alpha\\
XD^2\operatorname{diag}(f)\alpha\end{bmatrix},
\qquad
f_i=t_i^{-3}\ell_{t_i}(D_{t_i}X^pD_{t_i}X^L).
\tag{8}
\]

The two mixed core-tail terms vanish for these tensors because both long
covectors annihilate the star marks. They do not vanish for a tensor using
a star covector. For the latter case the exact formula from the same pinned
source, for \(3\le L\le s-1\), is

\[
\alpha\otimes b_*^*\otimes\chi_L
\quad\longmapsto\quad
\begin{bmatrix}0\\0\\-XD^{L-2}\alpha\\0\end{bmatrix}.
\tag{9}
\]

The fourth row in (9) is zero because its radial term and its actual
core-tail correction cancel. Formula (9), rather than (8), is required
in the full-face argument in `FULL_GAMMA_STAR_CORE.md`.

## 5. Reproducibility and scope

`verify_higher_overflow.py` checks (2)--(5) by exact polynomial arithmetic,
using the independent recurrence of remainders modulo \(P_t\), and records
the finite tested range in `HIGHER_OVERFLOW_CHECKS.json`. Those computations
are controls for transcription and signs. The proof above supplies the
all-dimensional statement.

The roots of \(Q_a\) are used to establish nonempty detector opens. They
do not restrict the final actual-factor parameter family to these nodes,
and the identities here make no direct claim about a whole stacked tensor
system or about the original Friedland conjecture.
