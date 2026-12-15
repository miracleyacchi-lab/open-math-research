## Persistence and the price of a nonzero true projection

The positive increments, if any, form a terminal interval. Indeed suppose \(d=1\) at step \(v\) with \(t=w-v\ge2\), and add a remaining label \(l\). In the last display's notation,
\(\pi(F_l)=(D_z-z_l)g_l\ne0\); nonvanishing follows by symmetry and spanning. Now \(g_l\) is independent of \(\pi(F_l)\), since otherwise it would be an eigenvector of a diagonal with all block values distinct and would be supported on a single block. On every block \(i\ne l\), its value is proportional to \(\pi(F_l)\) on that block. Lifting \(g_l\) to \(P\) therefore gives an element of \(T_{v+1}\) outside \(T_v+\langle F_l\rangle\). Hence \(\tau_{v+1}-\tau_v=1\). Thus for some \(0\le v_0\le w-1\),
\[
                \tau_v=\max(0,v-v_0)\qquad(0\le v\le w-1).
\]

Suppose \(\tau_{w-1}>0\), and work at this last cut. The scalar code \(L'\) is the row code of the lines \(\ell_i\) up to column scaling. It is a weighted evaluation code of polynomials of degree \(<e\) at the same \(R\) distinct nodes \(z_i\) used above. Indeed the graph displacement has rank one, so its chart matrix is \(M_{ij}=u_i v_j/(z_i-z_j)\) with nonzero factors. Ordinary Lagrange interpolation on the input nodes has chart matrix
\[
 \frac{\prod_{k\ \mathrm{input}}(z_i-z_k)}
 {(z_i-z_j)\prod_{k\ \mathrm{input},\,k\ne j}(z_j-z_k)} ,
\]
differing only by nonzero scalings of output and input coordinates.

If \(\delta_*>0\) in the actual-label code construction, choose a word of \(C_*\) zero on a prescribed \(\delta_*-1\) positions and nonzero elsewhere by full spark. The product inclusion puts a weighted evaluation \(e\)-plane on \(R'=R-\delta_*+1\) remaining nodes inside the shortened generic Gale space. This shortened space has dimension \(h-\delta_*+1\) in \(\mathbb C^{R'}\) and is generic there: the fixed-coordinate shortening of a general \(h\)-plane has this dimension and the general-linear action on the retained coordinates is transitive. We have \(R'\ge3\) as the shortened space contains the \(e\)-plane and has positive codimension. Such weighted evaluation planes cost at most \(2R'-4\) parameters, normalizing three nodes by a fractional linear map (the induced homogeneous change of polynomial basis is absorbed by individual multipliers) and one overall scalar of weights. Containment of a fixed \(e\)-plane costs \(e(R-h)\) by Grassmannian dimension. Thus
\[
   \delta_*>0\ \Longrightarrow\
                 e(R-h)\le 2R-2\delta_*-2 .                      \tag{9}
\]
In particular where the right side is too small already at \(\delta_*=1\), the kernel bound improves to \(d_*\le H-q\), and if \(Q=S\) the residual movement space vanishes. This is a necessary consequence for positive increments, not a classification of all possible contact spaces.
