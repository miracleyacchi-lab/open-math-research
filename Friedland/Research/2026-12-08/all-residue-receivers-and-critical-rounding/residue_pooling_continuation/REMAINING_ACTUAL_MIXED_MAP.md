# The exact actual mixed map remaining after the local interpolation theorem

2026-12-08. This note specifies the remaining original Jacobian problem.
It proves the displayed kernel identity and dimension implications. It
does not prove that the mixed map is generically injective.

## 1. Shared factors and pure labels

Work over \(\mathbb C\), and let
\[
A=\bigoplus_{i=1}^{N}A_i,\qquad \dim A_i=d_i\in\{2,3\},
\qquad \dim B=\dim C=m.
\]
Set \(a=\sum_i d_i\), \(L=2m-2\), \(H=m^2-r\). There are exactly
\(r\) actual labels \((x_\ell,y_\ell,z_\ell)\).
Choose a set \(J\) of \(k\) mixed labels. Every other label is pure:
its first factor is supported in exactly one \(A_i\). Write \(I_i\)
for these labels and \(n_i=|I_i|\), so \(\sum_i n_i=r-k\).
For \(\ell\in J\), write \(x_\ell=\sum_i x_{i\ell}\) with
\(x_{i\ell}\in A_i\).

All \(r\) first arms are included before any of the remaining arms.
They span
\[
A\otimes W,\qquad
W=\operatorname{span}\{y_\ell\otimes z_\ell:1\leq\ell\leq r\}
\subseteq B\otimes C.
\]
The same actual \(W\), and hence the same marked long pairs, are used
for every block. None of the following identities assumes
\(\dim W=r\).

Define \(K_i\subseteq A_i^*\otimes B^*\otimes C^*\) by the literal
equations
\[
\begin{aligned}
F_i(u,y_\ell,z_\ell)&=0
&&(\text{all }u\in A_i,\ 1\leq\ell\leq r),\\
F_i(x_\ell,v,z_\ell)&=0
&&(\ell\in I_i,\ \text{all }v\in B),\\
F_i(x_\ell,y_\ell,w)&=0
&&(\ell\in I_i,\ \text{all }w\in C).
\end{aligned}
\tag{1}
\]
The annihilator after the first arms and all pure-label long arms is
exactly \(K=\bigoplus_i K_i\). This is an equality of actual spaces:
the first arms split over the direct sum of \(A_i\), and a pure long
arm is supported only in its own summand.

When the local interpolation theorem applies to \(d_i,n_i,r-n_i\),
its conclusion is
\[
\dim K_i=[d_i m^2-n_i(d_i+2m-2)-d_i(r-n_i)]_+
        =[d_iH-Ln_i]_+.
\tag{2}
\]
At other counts the right-hand side remains a universal lower bound.
The companion critical-range proof supplies the local theorem at the
floor and ceiling counts for \(d_i=2,3\). It does not authorize every
smaller \(n_i\) without checking its range.

## 2. The exact mixed evaluation map

For a nonzero vector \(y\in B\), let
\[
y^\perp=\{\beta\in B^*:\beta(y)=0\},
\]
and define \(z^\perp\subseteq C^*\) in the same way.
For each mixed label the remaining two long arms give
\[
\begin{split}
\Phi_\ell:\bigoplus_iK_i&\longrightarrow y_\ell^\perp\oplus z_\ell^\perp,\\
(F_i)_i&\longmapsto
\left(
\sum_i F_i(x_{i\ell},\,\cdot\,,z_\ell),\
\sum_i F_i(x_{i\ell},y_\ell,\,\cdot\,)
\right).
\end{split}
\tag{3}
\]
The outputs lie in the displayed annihilators because the first line
of (1) already vanishes at each marked long pair, for every first
factor. Put
\[
\Phi=\bigoplus_{\ell\in J}\Phi_\ell.
\]
The original full tangent span has annihilator
\[
\boxed{\ker\Phi.}
\tag{4}
\]
Indeed, (1) lists all first arms and all pure long arms, while (3)
lists precisely the two remaining long arms of every mixed label.
There are no further equations or freely chosen replacement rows.

Consequently, for a proposed specialization, full original tangent
span is equivalent to injectivity of this particular \(\Phi\).
Its target dimension is exactly \(kL\) when all marked long vectors
are nonzero.

## 3. The exact dimension obstruction

Set
\[
\delta(n)=\sum_i[d_iH-Ln_i]_+,\qquad
O(n)=\sum_i[Ln_i-d_iH]_+,\qquad
\sigma=Lr-aH.
\]
Using \([v]_+-[-v]_+=v\) and \(\sum_i n_i=r-k\) gives
\[
\boxed{\delta(n)=kL-\sigma+O(n).}
\tag{5}
\]
If the original tangent span is full, then
\(\delta(n)\leq\dim K\leq kL\), so necessarily
\[
\boxed{O(n)\leq\sigma.}
\tag{6}
\]
If the expected local dimensions in (2) hold, then
\(\dim K=\delta(n)\), but (6) is still only a dimension condition:
it does not prove injectivity of (3).

For a perfect budget \(\sigma=0\), choose
\[
n_i=\left\lfloor\frac{d_i r}{a}\right\rfloor,\qquad
k_0=r-\sum_i n_i.
\]
Then \(O(n)=0\) and \(\delta(n)=Lk_0\). Whenever (2) applies,
the remaining map at \(k=k_0\) is square in dimension:
\[
\Phi:\mathbb C^{Lk_0}\longrightarrow\mathbb C^{Lk_0}
\]
after choosing actual bases. Its determinant is the remaining
nonvanishing obligation; matching dimensions is not its proof.

## 4. Precisely which variables may still vary

The spaces \(K_i\) depend on the common marked long pairs and the
pure first factors. They do not depend on \(x_{i\ell}\) for mixed
labels: first-arm equations use all of \(A_i\), independently of
the original first vector.

Thus the mixed first factors may be varied after defining \(K_i\).
Nevertheless the maps in (3) are coupled evaluations at the same
actual \((y_\ell,z_\ell)\). They are not independently generic
linear maps from the \(K_i\).

A proof that an actual full minor of (3) is nonzero at one admissible
tuple would, by the ordinary nonzero-polynomial argument, give an
open set of full original Jacobians. The local packet and anchor
certificates only establish (2); they do not establish that final
minor. Any graph, collision, or mixed-point construction proposed
next must meet this explicit obligation.

## Dependencies and scope

The tangent-arm identity is the standard derivative of a rank-one
tensor, as in Abo--Ottaviani--Peterson, Lemma 2.2, and Friedland's
original Jacobian formulation. Equations (1)--(6) are direct linear
algebra. The local dimension substitution uses the companion residue
theorem, the retained multiple-of-three theorem, and the retained
two-dimensional theorem with their stated ranges.

The four-interval numerical budget test in the companion arithmetic
proof decides (6) for pair/triple counts. It does not decide (4).
This note neither submits an official proof nor changes the open
status of the full assigned square problem.
