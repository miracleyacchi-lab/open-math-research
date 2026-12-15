# Vector quadratic excess on an actual affine fiber

This is the local shadow improvement used in ALL_RATIO.md. Keep the genuine fixed-\(T\) incidence and its normalized moving frames as in G62 and G66-GROWING-Q, over characteristic zero. At fixed \(T\), project one label's incidence to its first and third factors \((x,z)\), in local affine projective charts. On a generic constant-rank chart the second factor is an affine linear solution space: the pair equations are \(Tz(x,-)=0\) on the base, and \(Tz(-,y)=0\) and \(G(x,y)=0\) for every \(G\in P=\operatorname{im}T\) are linear in the normalized second coordinates. Use local algebraic/analytic coordinates \(u\) on the base and free affine fiber coordinates \(v\) on this \(y\)-space. The same chart is valid on the generic fixed-\(T\) fiber: first take maximal ranks of the incidence maps to \(T\) and to \((T,x,z)\); the rank relative to a fixed \(T\) is their difference, and on the constant-rank open linear pivoting in \(y\) gives the chart. Additional open chart constraints do not change local tangent or germ spans.

Write \(V\) for the fiber velocity space, \(M=\dim V\), viewed in the \(B=b-1\) own quotient. It contains the pure-second part of \(J_i\) annihilated by the actual \(F_i=Tz_i\). Hence \(M\ge m-n_1-\operatorname{rank}F_i\ge m-2a\). Indeed such a pure velocity annihilates \(P\) in the projected radial equation and its Hessian contribution is zero without varying \(z\). Conversely for a velocity varying only \(y\) those are exactly the unchanged \(T,x,z\) equations.

## Actual vector coefficients and affine baselines

Normalize an \(s\)-frame \(G_1,\ldots,G_s\) of \(P_i\) so the fixed coordinate functionals producing canonical frame constants are available, as in AGGREGATE_SHADOW. For a fixed own first-quotient vector \(\xi\), the linear functional \(\chi_\xi(G)=\langle \xi,G y_i\rangle\), with \(y_i\) the center value, vanishes at the center. Differentiation in the fiber gives the vector of linear terms
\[
             \big(-\langle \xi,G_j(0,0) v\rangle\big)_{j=1}^s .
\]
Each component here is an actual frame germ. The vector-valued germs of interest are products of these frame coefficients with projected radial coordinates, and the baseline consists of those coordinates times each of the \(s\) constant frame vectors. This uses the literal fact that the moving \(P_i\) is spanned by \(Tz_i'\) on the vertical family at a fixed pair: the \(z\) used to parametrize an affine \(y\)-fiber is not required to be that \(z_i'\).

Order base monomials \(u^\alpha\) first by graded lex, then view their full coefficient as a polynomial or germ in \(v\). At each label, after projecting the radial factor by the span of previous labels' radial germs, all scalar radial coordinate functions are affine in \(v\), because \(x\) is fixed over the fiber and \(y\) is affine. For each initial \(u\)-exponent \(\alpha\), let \(F_\alpha\subset\operatorname{Aff}(V)\) be the leading coefficient subspace of those scalar germs and \(R_\alpha=F_\alpha\cap V^*\), \(\ell_\alpha=\dim R_\alpha\), \(e_\alpha=\dim F_\alpha-\ell_\alpha\in\{0,1\}\). Finite-dimensional triangular elimination gives \(\sum_\alpha(\ell_\alpha+e_\alpha)=N_i\), the dimension of the projected scalar radial germs. Constant frame vectors give \(s\) copies of every \(F_\alpha\).

For any \(\ell_\alpha>0\), the leading quadratic terms at \(u^\alpha\) of the products with this \(\chi\)-family give the image of the map
\[
 A_{\rm own}\otimes R_\alpha\longrightarrow (\operatorname{Sym}^2 V^*)^s,
 \qquad D\longmapsto(\langle Dv,G_jv\rangle)_j.                 \tag{1}
\]
Indeed the scalar factors for \(R_\alpha\) have pure linear coefficient in \(v\), and all the frame factors vanish at \(v=0,u=0\). Any nonzero rank contribution to (1) is independent of the affine baseline, since every baseline coefficient at that initial exponent is affine. Distinct exponents are separated by the leading base order. If \(e_\alpha=1\), the product with its constant-bearing pivot also creates a linear coefficient modulo \(R_\alpha\): in any component whose fiber jet rank is \(k\), it adds at least \(\max(0,k-\ell_\alpha)\). Its other quadratic terms cause no collision with the quadratic class count.

## Why (1) has almost the full number of rows

Let \(A=a-1,B=b-1\). Suppose a generic actual \(e_0\)-plane in \(P_i\) evaluates injectively at every outside old first mark. If \(D:V\to A_{\rm own}\) in the kernel of (1) has rank \(t\), polarization with one member of \(\ker D\) shows that every \(G\in P_i\) annihilates \(\operatorname{im}D\otimes\ker D\). Count just that \(t\)-plane of \(A_{\rm own}\) and that \((M-t)\)-plane of \(B_{\rm own}\), not the entire variable \(V\). The ordered \(e_0\)-frame costs \(e_0 AB\); each matrix must annihilate this rectangle, and old second factors impose \(e_0\) conditions per old radial, by injective first evaluation. Subtract \(e_0^2\) for changes of frame basis. Dominance over the actual old pairs yields
\[
       t(M-t)\le d-e_0+\frac{t(A-t)+(M-t)(B-M+t)}{e_0}.       \tag{2}
\]
This is an incidence bound for every such kernel map, including ones chosen from the old data. In the same way, if all \(G\in P_i\) restrict to rank at most \(k\) on \(V\), then
\[
       (A-k)(M-k)\le d-e_0+\frac{M(B-M)}{e_0}.              \tag{3}
\]
The \(V\) cost in this last formula is the full Grassmann dimension. It need not be independent of any other data.

In the applications, \(m>Ca\), \(d=O(a^2)\), and either \(e_0\asymp b\), or \(e_0\asymp a\) with \(b/a^2\) as small as required. Equations (2), (3) then make the maximum kernel-map rank \(t_*\) as small a fixed fraction of \(a\) as desired, and guarantee \(k\) as close to \(a\) from below as desired; choose \(C\) large. This holds uniformly on the nonempty generic opens.

For \(\ell=\ell_\alpha\ge\rho a\), with small fixed \(\rho>0\), maps in (1) have domain dimension \(A\ell\); those in its kernel have rank at most \(t_*\), so their vector space dimension is at most \(t_*(A+\ell-t_*)\), or the weaker \(t_*(A+\ell)\), by the ordinary determinantal dimension. Thus loss per input is \(O(t_*/a+t_*/\ell)\) as a fraction of \(a\ell\); one may ignore the possible single constant here. If \(\ell<\rho a\), take one component of jet rank \(k\). For subspaces of linear forms of dimensions \(k,\ell\), their quadratic products have dimension at least \(k\ell-\binom{\ell}{2}\): choose adapted coordinates for their intersection and note that only unordered products of two distinct members of the intersection can duplicate. Include the extra \(e_\alpha\max(0,k-\ell)\) linear gains from a constant pivot. This also gives at least \((1-o_{\rho,\theta}(1))a(\ell+e_\alpha)\); explicitly here the relative loss is at most \((a-k)/a+\ell/a\).

Choose successively \(\rho\) small and the rank loss \(t_*/a\) still smaller. For every prescribed \(\theta>0\), the resulting genuine excess is at least \((1-\theta)aN_i\) at each label. Summing the genuine radial quotient dimensions as in G66 (at least \(r+H\), at both \(p<c\) and \(p=c\)) gives
\[
                 \dim\mathcal M-s(r+H)\ \ge\ (1-\theta)ar .
\]
All arguments take place in the original fixed-\(T\) incidence, with no formal result inferred solely from counts of available rows. The same leading-order argument with one component alone instead gives a half-strength gain, but is not used for the final coefficient.
