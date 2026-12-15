# Two-dimensional movement by residues, and limits of uniform movement

**Status.** Partial paper result for the [RECT-H3 target](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3), not a proof for all formats. We use the notation of the 2026-12-15 grassmann-plucker-movement proof, §1. All spaces are complex. The key distinction is between avoiding *every* competing plane and avoiding a particular plane provided by the geometric construction.

Let \(X,Y\) have dimensions \(A,d\). Let \(U\subset\operatorname{Hom}(X,Y)\) be given by \((A-k)d-e\) general rank-one cuts \(z_iF(x_i)=0\), \(0<e<d\). Fix generic \(x_0\); set \(E(F)=F(x_0)\), \(K_L=\{F\in U:F(L)=0\}\) for a \(k\)-plane \(L\). Call \(L\) admissible if \(\dim K_L=e\) and \(E|K_L\) is injective. Generically \(\dim U=kd+e\), \(E\) is onto and generic \(L\) is admissible: for each restriction, the remaining cuts have maximal rank on the corresponding quotient by coordinate product witnesses, and these finite open conditions intersect.

## 1. Positive theorem

For \(A=3,k=1,e=2\), **all** \(d\ge3\), the Plücker lines of \(E(K_L)\) for admissible \(L\) span \(\bigwedge^2Y\). Thus every subspace of dimension at most \(d-2\), even one depending on \(U,x_0\), is disjoint from some such plane: enlarge it to codimension two and apply exterior square of the quotient. Together with the preceding movement theorem this proves the entire \(e=2,\ A\ge k+2\) range. In particular the marked movement substitution with source dimension three and remainder two no longer needs target dimension at most three.

**Induction.** Allow \(d=2\) as base: two generic cuts give \(E(K_L)=Y\) for generic \(L\) by the same quotient test. Choose \(v_1,v_2,x_0\) a basis of \(X\). Append one scalar output \(f\) with two new cuts \(f(v_i)=z_i F(v_i)\), \(i=1,2\), where \(z_i\in Y^*\); these are genuine decomposable cuts. Leave the old cuts unchanged. The enlarged space has dimension \(d+3\). For \(x=a v_1+b v_2+t x_0\), \(t\ne0\), the enlarged kernel at \(x\) is a graph over the old kernel there, and
\[
 f(x_0)=-[a z_1F(v_1)+b z_2 F(v_2)]/t.
\]
At \(t=0\), take \(ab\ne0\), the old kernel of dimension two and the numerator not identically zero on it. Choose a regular local basis of the old kernel by a nonzero pivot minor. Multiply the enlarged evaluated wedge by \(t\) and specialize to zero. Up to nonzero scalar the result is the new axis wedged with \(E(F)\), where the old kernel vector \(F\ne0\) satisfies \((z_1-z_2)F(v_1)=0\). A nonzero residue ensures admissibility for generic nonzero \(t\). Such limits lie in the linear span of admissible wedges. Projection to the old wedge space already spans by induction, since the old spanning open can avoid \(t=0\). It remains to show these residue vectors span \(Y\).

**Witness for the last open condition.** Write \(F(v_1)=\alpha w,\ F(v_2)=\beta w\), with \((\alpha,\beta)=(b,-a)\). Impose \(d\) rank-one cuts
\[
 F(x_0)_j=p_j F(v_1)_j+q_j F(v_2)_j,\qquad L_j=p_j\alpha+q_j\beta.
\]
For \(j<d\) set \(L_j=L+\epsilon h_j\). The other \(d-2\) cuts are
\[
 (e_i^*+e_{i+1}^*)F(x_0+c_i v_1+d_i v_2)=0,\qquad
 c_i\alpha+d_i\beta=-L+\epsilon m_i,\quad 1\le i\le d-2.
\]
For nonzero \(\epsilon\) these give \(P_i w_i+Q_i w_{i+1}=0\) with \(P_i=h_i+m_i,\ Q_i=h_{i+1}+m_i\). Choose the \(P_i,Q_i\) pairwise nonproportional (choose \(h_1\) then successively \(m_i,h_{i+1}\)). At generic \([\alpha:\beta]\) the equations are independent and leave two freedoms including \(w_d\); independence after imposing \(F(x)=0\) also certifies independence of the cuts. Use \(z_1-z_2=e_d^*-e_1^*\), fixing \(w_d=w_1\). A generator has
\[
 w_j=(-1)^{j-1}\prod_{i<j}P_i\prod_{j\le i\le d-2}Q_i,\qquad j<d.
\]
These are a basis of binary forms of degree \(d-2\): evaluate successively at the roots of \(P_1,\ldots,P_{d-2}\), then use the last nonzero polynomial. Choose \(L\) whose root is not a root of \(w_1\), and \(L_d\) not proportional to \(L\). In the limit \(\epsilon\to0\) the output coordinates \(L_j w_j\) give \(Lw_j\) for \(j<d\) and \(L_d w_1\), a basis of degree \(d-1\). Hence \(d\) generic parameter values yield independent outputs also at some nonzero \(\epsilon\). This proves the desired finite list of open rank conditions. They intersect the induction open by irreducibility of the cut and auxiliary parameter space. The enlarged witness then gives a nonzero spanning minor on the unrestricted enlarged parameters. This completes induction.

## 2. Two obstructions for the stronger all-planes claim

**Compression.** Let \(k=1,\ e\ge A,\ d>(A-1)e\). The images of all \(F\in\ker E\) span at most \((A-1)e\) dimensions, since each kills \(x_0\) and \(\dim\ker E=e\). Take a nonzero \(z\in Y^*\) annihilating these images. The subspace \(U_z=\{F\in U:zF=0\}\) has codimension at most \(A\) and contains \(\ker E\), so \(\dim E(U_z)\ge d-A\). Choose \(S\subset E(U_z)\) of dimension \(d-e\). Then \(E^{-1}S\subset U_z\) because \(\ker E\subset U_z\), and \(\dim E^{-1}S=d\). Restriction to any line lands in the \((d-1)\)-dimensional space of maps to \(\ker z\). Thus a nonzero kernel element exists, and for admissible lines its evaluation is nonzero in \(S\).

**Dual obstruction.** Let \(A=3,k=1,\ f=d-e\ge2,\ d>2f\). Write the \(N=d+f\) generic cuts as \(z_i F(v_1+b_i v_2+c_i x_0)=0\), let \(M:\mathbb C^N\to Y^*\) have columns \(z_i\), \(K=\ker M\) of dimension \(f\), and \(B,C\) diagonal with entries \(b_i,c_i\). At \(x=v_1+t v_2+u x_0\) with \(t\ne b_i\), eliminating \(F(v_1)\) and cancelling the \(F(v_2)\) coefficient gives
\[
 E(K_{\langle x\rangle})^\perp=M(C-uI)(B-tI)^{-1}K .
\]
Indeed the multipliers of the cuts must satisfy \(M(B-tI)\lambda=0\); all compatibility conditions arise this way. Choose a nonzero row \(w\) killing \(K+BK+CK\), possible as \(N>3f\). Both \(w,wB\) kill \(K\) and are independent: \(B\) has simple spectrum and no coordinate vanishes identically on the generic \(K\). Thus choose an \(f\)-row full-rank map \(Q:Y^*\to\mathbb C^f\) with first two rows of \(QM\) equal to \(w,wB\). In \(QM(C-uI)(B-tI)^{-1}K\) row two equals \(t\) times row one. Hence the \(f\)-plane \(S\subset Y\) spanned by rows of \(Q\) meets the evaluated kernel nontrivially. This closed incidence extends to every admissible line by regularity on the admissible open.

Neither obstruction disproves H3. Actual packing can involve restricted competitors rather than arbitrary \(S\).

## 3. Scope and primary references

The [live H3 statement](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) lists R1.H1 proved and R1.H2 open at the check. [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191) use specialization and projection for Segre secants; [Chiantini–Ottaviani](https://arxiv.org/abs/1103.2696) investigate identifiability in a small-rank regime. [Blomenhofer–Casarotti](https://arxiv.org/abs/2312.12335) treat invariant secant nondefectivity. These references motivate the distinction between secant rank and stronger auxiliary requirements; none is used to infer full critical-rank interpolation here. No formal verification or priority claim.

## 4. General boundary theorem

**For \(k=1\), every \(1\le e\le A-1\) and every \(d\ge e\) have full Plücker movement when \(A\ge3\).** This includes the new boundary \(A=e+1,\ e\ge2,\ d\ge 2e\). For fixed \(A\) the range of \(e\) that works for all arbitrarily large \(d\) is sharp by compression in §2. The case \(e=1\) and the range \(A\ge e+2\) follow from the predecessor; the temporary convention \(e=d\) means full evaluation, obtained by the quotient test. It remains to prove the boundary.

Induct on \(e\) starting with §1, and for \(A=e+1,\ e\ge3\) induct on \(d\) starting at \(d=e\). Let \(H=\langle v_1,\ldots,v_{A-1}\rangle\) complement \(x_0\). Add a new scalar coordinate \(f\) and the \(A-1\) cuts \(f(v_j)=z_j F(v_j)\), the correct increment. For \(x=y+t x_0,\ y=\sum a_j v_j\) the enlarged evaluated plane is again a graph, with last functional \(-\theta_y/t\), where \(\theta_y(F)=\sum a_j z_jF(v_j)\). Its old projection spans the old exterior power by induction on \(d\). On a constant-rank chart for \(K_{\langle y\rangle}\), multiplication of the evaluated wedge by \(t\) and specialization gives, up to scalar, the new axis wedged with the evaluated \((e-1)\)-plane
\[
 E(K_{\langle y\rangle}\cap\ker\theta_y),
\]
provided the old kernel has dimension \(e\), the extra equation is independent and the restricted evaluation has rank \(e-1\). This is multilinearity of the wedge: terms with two new-axis factors vanish.

For the residue open alone impose \(d\) old cuts \(F(x_0)=F(x'_0)\) coordinate by coordinate for a generic \(x'_0\in H\); take the remaining \((A-2)d-e\) old cuts generically in \(H\). Set \(z_j=0\) for \(j>1\). For \(a_1\ne0\), the extra condition is precisely one more rank-one cut \(z_1F(v_1)=0\). Choose \(v_1,z_1\) generically with the other cuts and complete the basis of \(H\). Thus on \(H\) we obtain \((A-2)d-(e-1)\) generic cuts with evaluation at \(x'_0\). By induction on \(e\) the evaluated residues span \(\bigwedge^{e-1}Y\). For generic \(y\), the old kernel before that last cut has dimension \(e\) by the quotient test on \(H/\langle y\rangle\); hence the last cut is independent. Restricting the spanning family to these generic \(y\) with \(a_1\ne0\) preserves its span by density. Take a finite spanning list. These residue nonvanishings and the old projected spanning condition are open on the same irreducible parameter space and therefore coexist, even though witnessed separately. As in §1 the successful enlarged minor transfers to unrestricted cuts. This closes both inductions. This is a theorem on the movement step, not on every remaining packing step of H3.
