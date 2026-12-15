# Two graph sources close the upper Fourier strip at all aspect ratios

**M.** In strict H3 let \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L,\ \sigma=rL-cE\). Suppose
\[
       d=b-1+\delta,\quad 1\le\delta\le a-4,\qquad
       \alpha=a-1-\delta,\qquad
       \alpha\ge120 \quad\text{or}\quad(8\le\alpha<120,\ a\ge720).
\]
Then all corresponding \(b,c\) have full actual tangent rank. This is the entire range \(b\le d\le L-3\) except the indicated low-\(\alpha\) ranges. The companion all-residue plain-receiver result covers the latter when \(\lfloor L/\alpha\rfloor\ge a+1\). No solution for arbitrary normal dimensions is asserted.

## 1. Layout and size checks

Write \(E=2L-\alpha,\ T=2c-r\), \(g=a-5,\ f=\delta+2=a+1-\alpha,\ m=\lfloor g/2\rfloor\). For a positive part \(e\) use a block with \(v=\lfloor Le/\alpha\rfloor\) or \(v=\lceil Le/\alpha\rceil\), \(n=2v-e\) labels and \(h=v-e\) Gale rows, excess \(Le-\alpha v=nd-hE\). As in the all-width-center proof, at strict floors call this excess \(s\), at strict ceilings call its negative \(\chi\). The sum of part sizes is \(T\), and summing all floors costs at most \(c\) by \(LT=\alpha c-\sigma\). Increase nonintegral floors by one until the cost is \(c\), or until all have been increased; in the latter case fill the remaining units with \(e=0,v=1\) plain two-label blocks. Thus label and row counts sum to \(r,r-c\) and total deficit dominates total positive excess.

For \(\alpha\ge120\) put \(p=\lceil\alpha/10\rceil\). Here
\(T+1>(r-1)(\alpha-1)/(E+1)\ge(a-4)(\alpha-1)/4>p^2\), since \(E+1\le4b\), \(r-1\ge(a-4)b\). Thus \(T\) splits into parts \(p,p+1\) by making \(T\bmod p\) of the \(\lfloor T/p\rfloor\) parts one larger. We have \(d\ge a,\ h\ge d/10-1,\ h\ge12,\ v\ge\alpha/5\), using \(d\ge\alpha\) for the last two. Also \(n\le4b(1/10+2/\alpha)+2<b/2\). In particular any lower-upper pair of blocks fits on distinct coordinates in dimension \(b\). Further,
\[
    mh-fe-\alpha\ \ge\
    \frac{(a-6)(a-10)}{20}-\frac{(a+21)^2}{40}-a
    =\frac{a^2-114a-321}{40}>0 .
\]
Here \(f e\le (a+1-\alpha)(\alpha+20)/10\le(a+21)^2/40\). For any lower and upper pair, with upper data primed, for \(0\le k\le\min(g,h')\),
\[
                 (g-k)(h'-k)+kv\ge2\alpha.
 \tag{1}
\]
For \(k\ge10\) use \(kv\) alone. For \(k<10\), use \((\alpha-12)(12-k)+k\alpha/5\ge2\alpha\), since \(a\ge\alpha+2\).

For \(8\le\alpha<120,\ a\ge720\), instead take \(T\) unit parts \(e=1\) (\(T\ge0\) by the same critical bound). Then \(v\ge\lfloor (2a-2)/119\rfloor\ge12,\ h\ge11\) so \(m h>f e+\alpha\). The only possible lower-upper pair uses \(v=\lfloor L/\alpha\rfloor,\ v'=v+1\), with \(4v+1\le b\) because \(L\le2b-2\). Each lower or balanced block has \(2n\le b-1\), and a strict upper block has \(2n'\le b\): if \(\alpha v<L\), then \(8v\le2b-3\) so \(4v+2\le b\) by integrality. In place of (1) it suffices that its left side exceed \(s+\chi-2=\alpha-2\), as all positive parts are identical. This holds for \(k\ge10\) by \(kv\ge120\), and for smaller \(k\) by \(g\ge715,\ h'\ge12\).

## 2. Actual graph with two distinct sources

Use the graph notation of the above-quadratic all-residue proof: \(b\) distinguished coordinate pairs, \(F\) spanned by \(f\) group indicators, \(\beta\) the all-ones functional, \(b-f\) annihilator pairs in row \(e_0\), one mixed and \(g\) ordinary graph rows. Take two classes of ordinary rows of sizes \(m,g-m\); the mixed row is in class 1. The source in class \(\ell\in\{1,2\}\) is now
\[
                           P_\ell=R+\ell Q_2 .
\]
To realize it, an extra row \(j\) uses the \(b-1\) eigenpairs \((e_j+\theta(e_0+\ell e_2),z_\theta)\) for \(M_j:B\to\ker\beta\) restricted to \(\ker\beta\), giving the graph \(-P_\ell M_j+c_j\beta\). The mixed row adds the fixing pair \((e_j+e_0+e_2,(I-M_j)^{-1}g_0)\), \(\beta(g_0)=1\), giving \(c_j=-P_1(g_0)\). The pair count is \(r\) and the free coordinates in \(W\) are \(R\in F,Q_1,Q_2\in B^*\), and the \(g\) ordinary \(c_j\)'s. Multipliers at selected labels are freely variable off their own coordinate, with that coordinate adjusting their \(\beta\)-value invisibly. Thus each selected normal has dimension \(d\) for generic multipliers by the same independent mixed equation.

For each selected block, distribute the owned coordinates among the \(f\) groups with at most \(v\) in any group, allowing zero in a group. This can be done simultaneously for two disjoint blocks: put their labels consecutively in round-robin order through the same groups, then distribute the remaining labels in the same manner. Each group is globally nonempty since \(b\ge f\); each block uses at most \(\lceil n/f\rceil\le v\) in each group.

Use the normalized divided secant equations, roots and the degree-\(<v\) right code \(U\) of the all-width-center proof. At the cyclic limit, at column \(j\),
\[
         Q_{2j}=\lambda^{-1}z^{v-e}S_j,\qquad
         Q_{1j}=-(1+w_j\lambda^{-1} z^{v-e})S_j ,
\]
with \(\deg S_j<e\), vanishing additionally at the own node if owned. The \(f\) group polynomials of \(R\) have degree \(<v\), vanishing on their own group nodes. Thus candidates have dimension \(N_0=be-n+fv-n\) and graph tests have dimension \(N_1=n+gh\), with \(N_0-N_1=Le-\alpha v\). The mixed row tests \(P_1\) pointwise; the ordinary rows test their indicated \(P_\ell\) modulo \(U\).

## 3. No common zero on a surviving source; individual block ranks

If one list \(P_\ell\) vanishes identically then all the \(S_j\)'s in each group agree and its group polynomial \(R\) is a multiple of \(z^{v-e}\) with residual degree \(<e\). Such candidates have dimension at most \(f e\). If both lists vanish the candidate is zero. For a nonzero candidate with one identically zero list, the other list has at most \(v-1\) common zeros among selected nodes, so each of the other class's ordinary rows imposes \(h\) independent conditions by Vandermonde. The cost \(m h>f e\) excludes the case generically.

For any remaining candidate let \(z_\ell\) count the common zero nodes of list \(P_\ell\) (thus \(z_\ell<v\)). The ordinary rows all have full cost \(h\), and only the mixed row loses \(z_1\) from its pointwise cost. If \(z=\max(z_1,z_2)>0\), fix a list realizing this maximum and its zero set. For fixed \(R\), the required \(S\) values cost at least \((b-1)z\) dimensions when \(z<e\), and all \(be-n\) vertical dimensions when \(z\ge e\). Indeed evaluation on the zero nodes is independent in each polynomial column up to its degree bound, except for the already imposed own zero at each owned node in the set. These affine conditions can also be inconsistent.

For \(0<z<e\), the net cost above \(N_1\) is therefore at least \((b-2)z>\alpha-2\). For \(z\ge e\), it is at least \(be-n-(v-1)\). In the large-\(\alpha\) regime \(e\ge12\), \(v\le n<b/2\), so this exceeds \(\alpha-2\). In the unit regime \(n\le b/2,\ v=(n+1)/2\), so it is at least \(b/4>\alpha-2\). In both cases this exceeds the projective overhead \(N_0-N_1-1\le\alpha-2\). Hence no nonzero surviving candidate has any common zero in either list.

With both zero sets empty the full cost is \(N_1\), giving actual kernel dimension \(s\) at a lower block, zero at upper and balanced blocks, by the same projective incidence argument. Conditioned on a fixed surviving lower candidate, all its ordinary scalar lists are independently free in \(U\) since every node has a nonzero multiplier coefficient in each class.

## 4. Dual annihilation and cross-block incidence

On an upper block use the reduced target \(N'=\mathbb C^{n'}\oplus(\mathbb C^{n'}/U')^g\). For a fixed dual vector \(\theta\), every class with a nonzero ordinary dual component has a support of at least \(v'+1\) nodes by the dual code distance. Varying that class's multipliers on this support spans, in the dual of candidate space, all component evaluations of its \(P_\ell\) list at the supported nodes. Indeed at each node a nonzero dual entry permits arbitrary coefficients off the own column, and that column vanishes there identically. As the polynomials have degree \(<v'\), the annihilator of these evaluations is exactly the kernel \(P_\ell=0\). Thus for both classes present, annihilation by \(\theta\) costs exactly \(N'_0\) independent conditions and for one present at least \(N'_0-f e'\).

The one-class case cannot occur generically: such projective dual vectors have dimension at most \(n'+(g-m)h'-1\), strictly smaller than \(N'_0-f e'=n'+g h'-\chi-f e'\) by §1. For a mixed-only vector with support \(z'<e'\), even the \(S\)-columns alone give cost \((b-1)z'>z'-1\); if \(z'\ge e'\), they give \(be'-n'\ge n'\) by \(n'\le b/2\), again enough. Consequently all nonzero upper duals involve ordinary components. By the lift-and-subtract argument in §3 of the all-width-center proof, pure ordinary outputs surject onto the actual cokernel, whose dual is identified with the reduced dual on these coordinates. The same argument applies because the ordinary scalars are again unrestricted coordinates and the vertical equations and the mixed condition use none of them.

Now fix a lower candidate, an upper dual vector and all upper graph data satisfying its annihilation equations. Write \(B\) for the \(g\times h'\) matrix of ordinary dual coordinates. The upper cokernel functional's extension off the ordinary axes is independent of the lower graph multipliers because the actual \(W\)-coordinates are free and the upper selected graph equations involve only upper columns. The condition of obstructing all transfers gives the affine system \(C^t B=D_{\rm fixed}\) of the all-width-center proof, where the lower scalar lists \(C\) range independently over their entire \(v\)-dimensional code. For \(k=\operatorname{rank}B\) the extra cost is at least \((g-k)(h'-k)+kv\). Indeed \(B\) before graph annihilation is unrestricted except for the nonzero-class requirements, the annihilation cost \(N'_0\) is constant there, and the final affine system costs \(kv\) if consistent. By §1 this is strictly larger than the combined projective overhead \(s+\chi-2\). Therefore every nonzero lower kernel vector transfers onto the entire upper cokernel by independent cross-coefficients.

## 5. Completion

Use the same openness and global projective incidence as in the all-width-center proof. The normalized charts persist to actual distinct powers, graph conditions intersect invertibility and simple spectra, and all pairs of blocks have simultaneous nonempty opens in the common actual configuration. The plain two-label blocks, when needed, are injective by the receiver calculation in the above-quadratic proof: with \(Q=0\), both sources equal \(R\), so the same two-image directness argument applies. The resulting block triangular Gale matrix has full row rank, its normal array is injective, and the actual critical tangent rank and integer-grid conclusion follow.
