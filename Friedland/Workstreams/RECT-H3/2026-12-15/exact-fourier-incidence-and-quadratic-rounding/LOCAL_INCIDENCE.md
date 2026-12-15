# Exact local Fourier budget via graph incidence

**M.** Use the actual high-normal graph strip with \(d=k(b-1)-\eta,\ a\ge2k+3,\ 1-k\le\eta\le a-2k-3\), and its notation \(G=a-k-3,\ q=k+\eta,\ \alpha=k(a-1)+\eta,\ C=a-k-2-\eta,\ E=(k+1)b+C\). The local block with \(n=(k+1)u-e<b\) labels and \(h=n-u\) Gale rows is injective under only
\[
    Ee\le\alpha n,\quad \text{and either }e=0
       \text{ or }k\le e<u,\ n\ge3e.                           \tag{I}
\]
Beyond the actual graph model this proof uses no Fourier-band packing, parity assumptions or coefficient rounding within a block.

## Extra property of the normalized owned-column cuts

Use the same normalized family \(p_n=z^n-1+\epsilon p_1\), limiting \(n\)-th roots and normalized own constraints in the many-high-normal-strips proof. Let \(Z\) be any set of \(z_0\le e-1\) marked nodes at which an \(S_j\) is required to vanish. For an outside column the allowed dimension is exactly \(e-z_0\). At an owned column \(j\) the dimension is
\[
 \max(0,e-z_0-k+\boldsymbol 1_{\{j\in Z\}}).                 \tag{16}
\]
Indeed first impose vanishing at all nodes of \(Z\) and at \(t_j\); the polynomial is divisible by the product of these distinct linear factors, whose constant term is nonzero. If that subspace is nonzero its dimension is \(d_0=e-z_0-\boldsymbol 1_{\{j\notin Z\}}\) and its lowest \(d_0\) coefficients can be arbitrary. The remaining \(k-1\) normalized tests are the middle-block evaluations of \(p_1S_j\). The same monomial witnesses \(z^{ju-j}\) produce the tails \(\sum_{\ell\ge j} S_\ell\zeta_j^\ell\) for \(1\le j\le k-1\); on this subspace the total evaluation at \(\zeta_j\) is zero, so these tails are the negatives of the corresponding low-prefix sums and the first \(\min(k-1,d_0)\) are independent. The coefficient of the product of the monomial variables is nonzero by the one-sided adjacent-block structure, just as in the owned-band proof. Thus the rank is maximal. All such properties for all \(Z,j\) coexist by intersecting finitely many nonempty opens of the common \(p_1\)-space. This also retains the full generic low-\(k\)-coefficient minor needed to parameterize owned solutions continuously. No condition of independent normal positions has been assumed.

## Incidence in the genuine graph parameters

At the normalized limit \(Q_{k+1,j}=z^{u-e}S_j\), with owned constraints above, and \(R_B=p_BT\), \(\deg T<e\). Take a fixed outside coordinate \(y_*\) in group B. For each mixed row choose the special radial value \(Y_j=y_*\), so its right-hand side in the graph equation is the same \(R_B\). This choice is compatible with freely specifying its selected multiplier values on a nonempty open: prescribe \(V_i=g_0+M_j y_i\) in the affine hyperplane \(\beta(V_i)=1\), with their own coordinate adjusted invisibly, and require the \(n\) differences \(y_i-V_i\) independent in \(\ker\beta\). This is an independent nonempty open because \(n<b\). Then complete \(I-M_j\) invertibly preserving \(\beta\) with \((I-M_j)y_*=g_0\); this makes the mixed \(Y_j\) literal. Ordinary rows likewise have unconstrained effective multipliers after own-coordinate adjustment.

For fixed nonzero remaining variables, \(S\) cannot be identically zero if the mixed equations hold, since then they force \(R_B\) zero at all \(n\) nodes and hence identically. Write \(t\ge1\) for the number of active nonzero columns, and \(Z\) for their common zero set among selected nodes, of size \(z_0\le e-1<u\). At each node outside \(Z\), the graph output is an arbitrary scalar linear functional of that row's selected-column multipliers (one nonzero coefficient \(S_j(t_i)\) suffices, and it cannot be the own column). Thus a mixed row imposes \(n-z_0\) independent affine equations; if its fixed right side fails at a zero node the solution is empty. For an ordinary row, all output vectors supported away from \(Z\) are attained, and in the quotient by the degree-\(<u\) evaluation code their rank is \(n-u=h\): the supported code intersection has dimension \(u-z_0\), by ordinary Vandermonde interpolation. The codimension on graph parameters is therefore at least \(T-qz_0\), where
\[
                    T=(G-q)h+qn .
\]

The entire normalized unknown dimension before common zeros is \(N_0=be-kn+e\). The last \(e\) is \(R_B\); by (16), imposing \(Z\) on \(t\) active columns loses at least \(tz_0-z_0\) (at most \(z_0\) owned labels are themselves in \(Z\)). Thus the projective unknown incidence has dimension at most \(N_0-(t-1)z_0-1\). If \(t\ge q+1\), this is strictly smaller than \(T-qz_0\) by (I): indeed \(N_0\le T\) is exactly \(Ee\le\alpha n\) on substituting \(u=(n+e)/(k+1)\). If \(t\le q\), use instead the upper bound \((q+1)e-1\), strictly smaller than \(q(n-z_0)\) since \(n\ge3e\) and \(q\ge1\). In either case the incidence is nondominant. There are finitely many active sets and zero sets, so generic actual graph multiplier values make the normalized map injective.

The rank minor persists to the genuine nearby nodes with distinct \(u\)-th powers. The condition \(Y_j=y_*\) was imposed to witness one rank-open point (it is not a restriction on the final open); after completing invertibly the proof intersects the required simple-spectrum opens just as in the original graph model. All candidate actual kernels are represented by the normalized variables, so block injection is genuine. The case \(e=0\) was already immediate from the core equations.

## An improved uniform consequence in the strips

Suppose now \(b\ge100a^2\), with the same strip and critical \(r,c\). The full H3 conclusion holds if either
\[
                       \alpha\mid L\qquad\text{or}\qquad rL-cE\ge2a\alpha .
\]
In fact each local budget (I) is exactly \(u\ge\lceil L e/\alpha\rceil\) when \(n=(k+1)u-e\).

Write \(x=\alpha/(k+1)\). For \(k\le2\) take \(p=\lfloor(\alpha-1)/(k+1)\rfloor\). For \(k\ge3\) also cap \(p\) by \(\lfloor(1-1/(2k+1))x\rfloor\); the resulting \(p\ge2k-2\) and \(p\ge x/2\), since \(x>2k-1\). The critical count \(e_{\rm tot}=(k+1)c-r\) satisfies \(e_{\rm tot}<x(a-k-1)\), as before. For \(k\ge3\) its lower bound from the critical interval is at least \(4k\); indeed \(e_{\rm tot}+1>(k+1)(\alpha-1)/(k+2)>4k+1\) with these sizes. For \(k\le2\), the earlier lower bound \(e_{\rm tot}\ge k\) suffices and \(p\ge2k-1\). Thus \(e_{\rm tot}\) splits into \(J=\lceil e_{\rm tot}/p\rceil\le2a\) parts \(k\le e_i\le p\). In the \(k\ge3\) case the required \(J k\le e_{\rm tot}\) follows from \(e_{\rm tot}\ge k p/(p-k)\), whose right side is at most \(4k\); the other case uses \(p\ge2k-1\).

Take \(u_i=\lceil L e_i/\alpha\rceil\) first. Then \(n_i=(k+1)u_i-e_i\) satisfies \(n_i<b,\ n_i\ge3e_i,\ u_i>e_i\): the upper bound is \(Ee_i/\alpha+k+1\), which is \(<b\) from the cap and \(b\ge100a^2\) (margin at least \(b/(2k+1)\) for \(k\ge3\), at least \(b/\alpha\) for \(k\le2\)); the lower bounds are immediate from \(E/\alpha,L/\alpha\). The sum of the minima is at most \(c\) if \(\alpha\mid L\), because then no rounding occurs and \(L e_{\rm tot}/\alpha=c-(rL-cE)/\alpha\). It is also at most \(c\) under the stated slack hypothesis, as rounding adds less than \(2a\). Absorb any leftover third directions by additional \(e=0\) blocks of \(u=1,n=k+1\). This gives exactly \(c\) total \(u\), hence \(r\) total labels. The blocks give actual full tangent rank.

**O.** The remaining arithmetic issue for this version is exact partition rounding when \(L\) is not a multiple of \(\alpha\) and the slack is smaller than \(2a\alpha\), unless one uses the separate large-width unconditional construction. More importantly these proven strips do not bridge every residue gap of \(d\) between adjacent \(k(b-1)\); no unrestricted H3 claim is made.
