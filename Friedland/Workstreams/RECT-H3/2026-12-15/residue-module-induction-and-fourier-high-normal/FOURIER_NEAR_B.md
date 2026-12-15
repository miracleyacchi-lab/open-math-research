# An unbounded negative family with normal dimension \(b-1\)

**M.** For any integer \(s\ge1\), take
\[
 a=2s+3,\qquad b\equiv4\pmod{2s},\qquad b\ge100(s+1)^3,
 \qquad c=(2s+1)b/2+s^2 .
\]
Then the strict rectangular H3 critical tangent span is full, with an integer-grid witness by the established bridge. In this family
\[
 L=b+2s+1,\quad r=(2s+1)b-2s,\quad E=2b+2s,\quad d=E-L=b-1 .
\]
Thus \(L<E<f(2)=2L-2\): this is the negative \(t=1\) budget, and \(d\) grows almost as fast as the largest pair dimension. The small-normal \(d\le b-2\) methods do not apply. This is a constructive all-obstruction result on the stated family, not unrestricted H3 or an archive-wide novelty assertion.

## Critical arithmetic and block sizes

The proposed \(r\) is the critical ceiling exactly when
\[
 \frac{(r-1)L}{E+1}< c\le \frac{rL}{E}.
\]
Here \(2c-r=2s(s+1)\). The upper inequality is equivalent after cancellation to \(b\ge2s(s+1)\). For the lower inequality,
\[
 \frac{(r-1)(2s+1)}{E+1} < (2s+1)^2/2
      =2s(s+1)+\tfrac12 < 2c-r+1 .
\]
These imply the claimed ceiling. Also \(a\le b<c<(a-1)(b-1)\) by the displayed size bound, and \(E-L=b-1>0\), \(2L-2-E=2s>0\).

Put \(J=2s+2\). Choose integers \(u_\ell\equiv1\pmod s\), \(1\le\ell\le J\), within distance \(s\) of \(c/J\) and summing to \(c\). Such a choice exists since \(c\equiv b/2\equiv2\equiv J\pmod s\): use the floor and ceiling in the common residue class. Set \(n_\ell=2u_\ell-s\) and \(h_\ell=n_\ell-u_\ell=(n_\ell-s)/2\). Then
\[
 \sum_\ell n_\ell=r,\qquad \sum_\ell h_\ell=r-c,\qquad
 |n_\ell-r/J|<2s,\qquad \gcd(n_\ell,u_\ell)=1 .
\]
For each block \(n=n_\ell,\ u=u_\ell,\ h=h_\ell\) we have \(u<n\le b\), \(u\ge s\), and
\[
                    b s-n\ \le\ (2s-1)(h-s+1).              \tag{1}
\]
Indeed (1) is \(n\ge[2s b+(2s-1)(3s-2)]/(2s+1)\). The slope of \(r/J\) in \(b\) is \((2s+1)/(2s+2)\), exceeding the slope \(2s/(2s+1)\) on the right by \(1/[(2s+1)(2s+2)]\). The difference at the stated threshold, before its additive constants, is at least \(25(s+1)\), which dominates \(2s+s/(s+1)+(2s-1)(3s-2)/(2s+1)\). The other size assertions follow from the same bound.

## Actual pair model for one block

Use \(b\) distinguished pairs with second-coordinate marks \(y_i\) the standard basis and first vectors
\[
 x_i=t_i^u e_1+t_i^{2u}e_2+e_3 .
\]
The \(n\) selected \(t_i\)'s are all \(n\)-th roots of unity; the other \(b-n\) values are generic and their \(u\)-th powers avoid all selected \(u\)-th powers. An independent \(e_0\) coordinate is retained. Let \(\beta(y_i)=1\) and add \(b-1\) pairs with first vector \(e_0\) and second vectors a basis of \(\ker\beta\). In each of the \(G=a-4=2s-1\) rows \(l\ge4\), take a map \(M_l:B\to\ker\beta\) with simple spectrum on \(\ker\beta\), and add the \(b-1\) eigenbasis pairs \((e_l+\theta e_2,z_\theta)\) of that restriction. The count is \(b+b-1+(a-4)(b-1)=r\).

The common radial annihilator \(W\) then consists precisely of bilinear matrices with
\[
 H_0=R\in\mathbb C\beta,\quad H_1=Q_1,\quad H_2=Q_2,\quad
 H_3(y_i)=-t_i^u Q_1(y_i)-t_i^{2u}Q_2(y_i),\quad
 H_l=-Q_2M_l+c_l\beta .
\]
Indeed the eigenbasis equations determine the displayed restrictions on \(\ker\beta\) with exactly one free scalar \(c_l\) per row; the distinguished radial equations determine row 3. Thus \(\dim W=1+2b+G=E\). A marked ordinary normal at \(i\) requires
\[
 R(y_i)=Q_1(y_i)=Q_2(y_i)=0,\qquad
 (t_i^u-t_j^u)Q_1(y_j)+(t_i^{2u}-t_j^{2u})Q_2(y_j)=0\ (j\ne i),
 \qquad c_l=Q_2(M_l y_i).
\]
These equations are also sufficient; the row 3 and other column equations follow. In particular \(R=0\) on each such normal. Each selected label has the minimal normal dimension \(b-1\) because \(t_i^u\ne t_j^u\) for every \(j\ne i\), using \(\gcd(n,u)=1\) among the selected roots.

## Genuine Gale kernel and exact Fourier parameterization

Use a block Gale matrix on the \(n\) selected labels whose right kernel is the degree-\(<u\) evaluation code on the selected \(t_i\), of dimension \(u\). The scalars occurring in any Gale-kernel candidate thus are evaluations of polynomials of degree \(<u\), one for each ordinary matrix coordinate. For each second column \(y_j\) denote its pair by \(Q_{1j}(z),Q_{2j}(z)\). Put
\[
 P_j(z)=(z^u-t_j^u)Q_{1j}(z)+(z^{2u}-t_j^{2u})Q_{2j}(z).
\]
It vanishes at all \(n\) selected nodes and is divisible by \(z^u-t_j^u\). At outside columns the factors \(z^n-1\) and \(z^u-t_j^u\) are coprime. At an owned column they share just \(z-t_j\), and the own two \(Q\)-vanishings force a double zero there. Thus in both cases
\[
 P_j(z)=(z^n-1)(z^u-t_j^u)S_j(z),\qquad \deg S_j<s .
\]
Dividing by \(z^u-t_j^u\) and comparing the degree blocks gives
\[
 Q_{2j}=z^{u-s}S_j,\qquad Q_{1j}=-S_j-t_j^u z^{u-s} S_j .
\]
At an owned column the extra condition is exactly \(S_j(t_j)=0\). These formulas are bijective between the remaining base-normal kernel and the allowed \(S_j\)'s; no independently generic Fourier modes are assumed.

## Pack actual graph tests

An outside column has \(s\) unknown coefficients, using a band of length \(s\). An owned column has \(s-1\), since \(S_j(t_j)=0\); its highest \(s-1\) coefficients determine it. If \(s=1\) owned columns are zero and need no band. Pack items of these sizes into \(G=2s-1\) bins of capacity \(h=n-u\). Their total is \(bs-n\), so (1) suffices: a sequential greedy packing wastes at most \(s-1\) slots per closed bin, and could not exhaust the last bin with a positive item left.

For a given graph row, place the assigned bands consecutively among Fourier exponents \(u,\ldots,n-1\). For an outside band starting at exponent \(q\), multiply \(Q_{2j}(t_i)\) by \(t_i^{q-(u-s)}\), putting its entire length-\(s\) coefficient interval at its slots. For an owned band starting at \(q\), use \(t_i^{q-1-(u-s)}\): its top \(s-1\) coefficients use its slots and its bottom one spills into exponent \(q-1\), either the preceding band or the allowed degree \(u-1\). All monomial exponents in these products are at most \(n-1\), so there is no cyclic wrap. Set coefficients for unassigned columns to zero.

These arbitrary label-by-label multiplier choices are **actual eigenbasis graph coordinates**: prescribe each vector \(M_l y_i\) by its coordinates on the second basis using the multipliers just defined, and adjust its \(y_i\) component to enforce \(\beta(M_l y_i)=0\). This adjustment is invisible at the label because the actual normal requires \(Q_{2i}(t_i)=0\). The vectors \(y_i\) are a basis so the prescriptions coexist. The condition on \(c_l\) is precisely that the resulting sum has no coefficients in degrees \(u,\ldots,n-1\). Starting with the rightmost band, its assigned coefficients must vanish since only later bands could spill there. Its full polynomial vanishes (for an owned band use its own zero), so remove its spill and proceed leftwards. This kills every \(S_j\) in the row. All rows together kill every \(S_j\), so the genuine Gale block injects.

The spectral restrictions used for actual pairs are nonempty opens and can be imposed after the demonstrated rank-open conditions, as in the pinned normal-graph construction. More explicitly, the row formula and block minor are polynomial/rational rank conditions on the full affine space of the maps \(M_l:B\to\ker\beta\); the calculation shows the minor is not identically zero, and hence it intersects the simple-spectrum opens. At such a point all pairs are literal. The normal and common radial dimensions are minimal in this witness, so the block minor persists on a nonempty open in unrestricted pair configurations. Permute labels for each required group; the finite nonempty opens coexist on a generic actual configuration. Assemble the \(\sum h_\ell=r-c\) Gale rows diagonally and, by the standard Gale identification, any actual tangent annihilator is zero. The integer-grid bridge uses the nonzero full tangent minor, not the complex roots as a claimed integer witness.

**O.** This does not resolve the other \(c\) values with \(d=b-1\), arbitrary odd dimensions, or general negative budgets. It demonstrates a real full-rank application of mixed \(Q\)-eigenbasis rows to an unbounded high-normal family.
