# Long fractional pure-arm interpolation beyond t≤a

**M, actual projected arms.** This extends the pure-arm interpolation lemma in the pinned \(\texttt{bounded-gale-closure-and-extended-negative-routing/FRACTIONAL_PURE_ARM.md}\) at \(\texttt{3f1cefdbae8fcaaf8eb7d636e56b7bb58f1d4fd7}\). Let \(A,B,U\) have dimensions \(a,b,e\), with \(a\ge3\). Let \(1\le s\le\min(e,a-2)\), \(t=e+s\le\min(b,r)\), and \(r\le ab\). For generic \(r\) actual pair labels, let \(\mathcal R\) be their radial span and \(E=ab-r\). If
\[
                            t(b-1)\le eE,
\tag{1}
\]
the \(t\) genuine pure second-factor arms at any selected \(t\) marks, labeled by suitable general auxiliary \(z_i'\in U\), form a direct sum of \(t\) subspaces of dimension \(b-1\) in \(((A\otimes B)/\mathcal R)\otimes U\). There is **no** condition \(t\le a\). The auxiliary \(z_i'\) are not required to be the original third factors.

In particular if \(J_i\) are the genuine contact planes with common pure second part of dimension \(M_y\), then \(H=\dim\sum J_i\) satisfies \(eH\ge t M_y\) under (1). The symmetric first-factor lemma follows by exchanging axes.

## 1. Column quotient and genuine old radials

Take the selected second factors \(y_i=f_i\), the first \(t\) distinct second basis vectors. Choose the selected \(x_i\) and an extra \(w\in A\) in linear general position (any at most \(a\) of these vectors independent), and choose a full-spark \(e\)-tuple code \(z'_i\), \(1\le i\le t\), with its first \(e\) members a basis of \(U\). A selected pure arm is represented by \(x_i\otimes f_j\otimes z'_i\), \(j\ne i\); its own radial arm consists of \(x_i\otimes f_i\otimes U\). Work in the decomposition by coordinate columns \(f_j\).

At a **nonselected column**, prescribe a missing set \(I_j\) of \(s\) indices from the first \(e\) labels. Quotient \(A\) to dimension two by genuine exterior radial arms with second factor \(f_j\), using a basis of the \((a-2)\)-dimensional kernel of the quotient. More explicitly pick functionals \(u_j,v_j\) with \(u_j(w)=1,\ v_j(w)=0\), such that \(v_j(x_i)=0\) precisely on the missing selected labels and \(u_j(x_i)\ne0\) there. These choices are possible: \(w\) and the \(s\) missing first factors span at most \(a-1\) dimensions, and no remaining selected first factor lies in that span. The projected \(t=e+s\) pure lines are independent: their second-coordinate \(e\) nonmissing labels are independent in \(U\), and the remaining \(s\) occupy distinct independent lines in the first coordinate. In the quotient by all these pure lines, \(w\otimes U\) surjects onto the \((e-s)\)-dimensional residual, and its kernel is exactly \(\langle z_i':i\in I_j\rangle\). Indeed a combination of the pure lines lying in \(w\otimes U\) must have all its nonmissing coefficients zero by their second-coordinate independence.

At a **selected column** \(j\le t\), prescribe only \(s-1\) missing indices, from the first \(e\), and exclude \(j\) if \(j\le e\). Quotient \(A\) to dimension three by \(a-3\) genuine old pair labels in that column. Send \(x_j\) to a first basis line and \(w\) to a second. In the last coordinate choose a functional vanishing on \(x_j,w\) and on the \(s-1\) missing factors, and nonzero on the remaining \(e\) selected factors; choose the second-coordinate functional nonzero on all missing factors (and with values \(0,1\) on \(x_j,w\)). This is possible since the vanishing list has \(s+1\le a-1\) independent entries. On the quotient by the selected radial arm \(x_j\otimes U\), the preceding two-coordinate proof gives \(t-1\) independent pure lines and a residual of dimension \(e-s+1\). The map from \(w\otimes U\) is onto with kernel exactly the missing \((s-1)\)-span in \(U\). In particular the selected radial arms, chosen coordinate old arms, and selected pure arms are jointly independent.

## 2. Balance missing slots and finish the exact count

The total missing count is \(\mu=bs-t\). The missing sets can be chosen so each basis coordinate is missing at most \(H_0=\lceil\mu/e\rceil\) times. Use integral bipartite flow from columns (demand \(s\) or \(s-1\)) to coordinates (capacity \(H_0\), edge capacity one), with only the indicated diagonal forbiddances. For any subset of \(z\le H_0\) columns, its accessible edge capacity is at least \(ez\) minus its number of forbiddances, which is at least its demand since forbidden columns have demand \(s-1\le e-1\). For \(z>H_0\), each coordinate is eligible in at least \(z-1\ge H_0\) columns and the total capacity \(eH_0\) suffices. Every cut holds, proving the balancing.

Set \(D_0=b-H_0\). Add \(D_0\) old radials \(w\otimes y_\ell\), with the \(b\)-by-\(D_0\) matrix of \(y_\ell\)'s having every \(D_0\) rows independent. In the residual quotients just computed, each individual auxiliary basis coordinate occurs in at least \(D_0\) columns, so its coefficients of these new radial arms are tested by a full-column-rank Vandermonde submatrix. Thus all new radial arms are independent modulo the entire preceding system. The total number of permitted radial labels (including the first \(t\) selected) is exactly
\[
 t+(a-3)t+(a-2)(b-t)+D_0
  =(a-1)b-\lceil(bs-t)/e\rceil
  =ab-\lceil t(b-1)/e\rceil .
\]
Condition (1) permits taking a subset of extra old labels of the desired size \(r-t\). These are actual first/second products. Joint independence is witnessed by a nonzero minor, giving an open for generic pair marks and suitable general auxiliaries. No arbitrary model for a quotient kernel was used. Since the contact pure pieces lie in \(S\otimes U\), directness immediately implies the claimed \(eH\) bound.

## 3. Exact useful arithmetic in the first layer

Write \(A_0=a-1,\ B_0=b-1,\ E=B_0+A_0+d\). Put \(Z=A_0+d\). For \(s=a-2,\ e=\lceil s B_0/Z\rceil\), the gate \(e\ge s\) follows, for example, if \(b\ge a+d\), and \(t=e+s\le b\) follows from
\[
                   b(1+d)\ge(a-2)(a-2+d).
\]
In particular both hold when \(b\ge\max(a+d,(a-2)^2)\). Then (1) holds, and
\[
 {t\over e}\ge {E\over B_0}-{Z^2\over(a-2)B_0^2}.
\]
Indeed \(e\le s B_0/Z+1\) and \(1/(1+x)\ge1-x\). The rounding loss in the earlier choice \(e\le a\) is thus replaced by the displayed explicit quadratic small error in the very-long-axis / small-deficit region. This estimate alone does not yet settle all \(E<2L\): it improves the actual pure-arm input, while its use in aggregate shadow, motion and coefficient controls requires further estimates. No GitHub write, finite experimental inference, or Lean claim is made.
