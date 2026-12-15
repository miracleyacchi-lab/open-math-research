# G51: actual quadratic chains, rank-restoring transfers, and all original full ranks at the mixed narrow width

**M.** Keep G49A/G51 normalized actual singleton rows and notation, with \(M>K\), \(1\le d\le K-2\). Let \(p\) denote the third length in this note (either original \(\ell\) or private \(\lambda\)); avoid confusing it with source support. For \(M\ge2d\), \(p\le M\), define \(h=M-p\). Suppose \(K\) can be partitioned into \(K-d\) chain lengths \(m_\nu\ge2\) such that \(m_\nu h\le M\) for every \(\nu\). Then their genuine normalized rows have exact rank
\[
                       \min(M(d+1),Kp).
\]
No G50F diagnostic row appears in this rank. Once both original ranks are established, G51D independently supplies the augmented intersection condition throughout the mixed narrow width.

**Consequences.**
1. For **every** genuine fractional \(M=K+d-1\) the original (non-augmented) full rank \(M(d+1)\) holds. Existing finite evidence for \(d\le8\) is used at exactly those finite complement cases already certified in G51; the new proof for \(d\ge9\) is analytic.
2. At that width the original **private** rank holds at \(K=d+3,d\ge9\), and more generally at \(K=d+j\) for any \(j\ge2\), \(d\ge2j^2\). The exact chain criterion above gives more regions without congruence. Section 4 proves the private rank throughout the entire mixed narrow width.
3. Thus G51D’s augmented intersection test, the original full rank, and the original private rank all hold throughout the mixed narrow width. Global graph existence and all narrower widths do not follow.

Pinned baseline G51 proof b1e827c0f66e764b7a54ecc857757d858039a91c and G49A aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f.

## 1. Literal chain specialization

Number the \(K\) middle coordinates and form disjoint directed paths of lengths \(m_\nu\), requiring exactly \(\sum(m_\nu-1)=d\) edges. Take \(v(T)=T^2\) so the diagonally completed \(\mathrm{DD}_{ij}=t_i+t_j\). Choose distinct nonzero slopes \(t_i\) with no pair sum zero. Assign each edge a disjoint pair \((u,v)\) of source labels, define its normalization column \(w=e_u-e_v\), and let \(W\) be their span in the ones kernel. Put \(T=\operatorname{diag}(t_i)\). The \(2d\) columns \((W,TW)\) are independent because each pair is disjoint and its slope difference is nonzero. Thus \(YW\) and \(YTW\) can be specified freely in the actual G49A normal form. For an edge \(j\to j+1\) prescribe \(Yw=e_{j+1}\), \(YTw=-e_j\). Concretely the two vectors are
\[
Y_u=(-e_j-t_v e_{j+1})/(t_u-t_v),\qquad
Y_v=(-e_j-t_u e_{j+1})/(t_u-t_v).
\]
Assign the unpaired labels arbitrarily one chain each, with \(Y_i\) the endpoint basis vector of that chain.

Let \(Z\subset\mathbb C^M\) be the generic \(p\)-plane which is the column image of the third-evaluation map \(\phi:\mathbb C^p\hookrightarrow\mathbb C^M\). Choose \(P\) of rank \(h\) defining \(Z=\ker P\). At a dual unknown \(X:\mathbb C^K\to(\mathbb C^p)^*\), write \(p_j=(z_i^\mathsf T X e_j)_i\in Z\). All \(dM\) normalized derivative equations are \(p_j=T p_{j+1}\) along each edge. On a length \(m\) chain every coordinate is a power of \(T\) on one endpoint sequence \(x\); the derivative kernel for that chain is
\[
                         \{x: PT^s x=0,\ 0\le s<m\}.
\]
The ordinary rows assigned to that chain are coordinate tests \(x_i=0\), up to nonzero scalars. This follows directly by the displayed pair formulas and \(p_j(t_i)=t_i p_{j+1}(t_i)\); the factors \(t_i+t_{\rm paired}\), positive powers of nonzero \(t_i\), and pair slope differences are all nonzero.

For any fixed \(m\) and coordinate subset \(I\), the restriction of the stacked \(PT^s\) to columns \(I\) has generic rank \(\min(mh,|I|)\). Indeed choose the rows of \(P\) supported on disjoint subsets of \(I\) of size at most \(m\), allocating exactly \(\min(mh,|I|)\) columns; Vandermonde makes each such stack have that rank. Nonempty opens for all subsets and lengths and full rank of \(P\) intersect. It follows that the derivative has independent \(dM\) rows under \(mh\le M\); every chain derivative kernel has dimension \(M-mh\). On a fixed chain all coordinate evaluations are full spark up to the dimension, and after its ordinary zeros the residual coordinate evaluations on any distinct external coordinates are likewise full spark up to residual dimension.

## 2. Independent row-selective transfer using actual \(W\) perturbations

Call a chain surplus when it has ordinary constraints in excess of its derivative kernel dimension, and deficient when it has surviving kernel dimension. In a surplus chain the coordinate images in the ordinary **cokernel** are full spark up to their dimension: upon omitting any selected subset of at most the surplus dimension, the complementary row set still has rank equal to the ordinary source dimension. This is the dual form of the preceding evaluation fact.

We show how to send a chosen ordinary row in a surplus chain toward a chosen deficient chain, independently for the two rows of one paired edge. In a deficient chain choose any one of its paired edges, with labels \(m,n\). For surplus pair \((u,v)\) change its normalization column by
\[
             w\longmapsto w+\eta\Delta,\qquad
             \Delta=\alpha(e_m-e_u)+\beta(e_n-e_u).
\]
All columns still kill ones, and \((W,TW)\) restricted to the paired labels stays invertible for small \(\eta\). Keep the entire derivative coefficient lists \(YW\), \(YTW\) fixed by solving for the \(Y_i\) on those paired labels; other \(Y_i\) stay fixed. At order one no other pair column induces changes at \(u,v\), since the original paired matrix is block diagonal. The two ordinary changes are
\[
 \delta Y_u=-Y(T-t_v I)\Delta/(t_u-t_v),\qquad
 \delta Y_v=-Y(T-t_u I)\Delta/(t_u-t_v).
\]
On the existing derivative-plus-ordinary kernel all components of the surplus chain vanish, so the long anchor \(e_u\) introduces no unwanted term. Each output at the two labels is a scalar multiple of the deficient chain's endpoint evaluation at that label. The two scalars can be prescribed independently. After removing nonzero normalizing powers and pair denominators, the \(2\times2\) determinant is
\[
 (t_m-t_v)(t_u+t_n)(t_n-t_u)(t_v+t_m)
 -(t_n-t_v)(t_u+t_m)(t_m-t_u)(t_v+t_n),
\]
which is not identically zero (at \(1,2,3,4\) it is \(75-96\)). Generic slopes satisfy all finitely many such required conditions. For multiple deficient chains use the corresponding linear combination of these \(\Delta\)'s. An unpaired row from a surplus chain is simpler: vary its \(Y_i\) toward the endpoint of a deficient chain independently, not affecting \(YW,YTW\).

Choose from each surplus chain at most its cokernel dimension many distinct ordinary row coordinates, and assign them to deficient chains using at most each deficiency many. This realizes \(\min(\text{total surplus},\text{total deficiency})\) transfers, because all donor coordinates can choose any deficient chain. Their images in each donor cokernel are independent (dual full spark); the evaluation functionals on each deficient chain are also independent (conditional full spark on the assigned distinct exterior indices). The row-selective changes above therefore give full possible rank on the actual ordinary kernel/cokernel. The nonzero Schur minor in \(\eta\) gives the desired exact ordinary rank on the literally unchanged derivative kernel, hence the asserted total. If there is no surplus or no deficiency, the original chain specialization already has exact rank. This construction uses only G49A's free \(Y,W,t_i,v_i,z_i\); both pair and perturbation witnesses are genuine nonzero opens.

## 3. Exact narrow applications

At \(M=K+d-1\) put \(n=d+1\), \(\lambda=\lfloor Mn/K\rfloor\), \(\ell=\lambda+1\). For \(K=d+3,d\ge9\), \(\lambda=2d-2\), \(\ell=2d-1\), \(M=2d+2\). Three balanced chain sizes fulfill \(m_\nu h\le M\) for \(h=3\) and \(4\), since \(4\lceil(d+3)/3\rceil\le2d+2\). Thus both ranks hold, now including \(d=10\) after genuine transfer. More generally for \(K=d+j,d\ge2j^2\), then \(\lambda=2d+1-j\), the genuine remainder is \(j^2-1\), and \(h\le2j-2\) for both tests. The \(j\) balanced chain lengths are all at least two, and
\[
 (2j-2)\lceil K/j\rceil
 \le (2j-2)(d/j+2)\le 2d+j-1=M.
\]
This proves both ranks in that unbounded variable-\(j\) family.

For completeness, the original full-rank overlap proof is now analytic in every remaining narrow \(d\ge9\). In the G49A original bin layout all bins are complete of length \(M\) because the rank is underfull (\(M(d+1)<K\ell\)). Assign ordinary the final bin. If width sum \(S\le M\), G49A already proves the rank. Otherwise \(S=K+d=M+1\), all \(K\) columns are touched and every cut between bins is split. Write \(M=q\ell+v\). The module of G49A has actual degrees \(q\) and \(q+1\) with cyclic shift by \(v\). The first derivative bin has shorter width \(q+1\), the only other width is \(q+2\), and the number of longer derivative bins is \(\lfloor dv/\ell\rfloor\).

* No longer bins: two consecutive derivative blocks of equal maximal width overlap at their one shared column exponent, as in G51B.
* At least two longer bins: adjacent such longer blocks merge, or a shorter followed by a longer merges with a distinct longer block staged first, as in G51B.
* Exactly one longer bin, \(q\ge2\): there is an adjacent shorter pair. The same shorter-pair mechanism as G51D works for **original** ranks, since the unaugmented G49A module already has the virtual degree bounds. The maximal block stages first with smaller scale; in the overlapping pair of shorter blocks the second sees one penultimate coefficient of the first. The first short ideal block has kernel polynomial \(G+T^q S_0G\) for constant \(G\) in the low degree subspace. For \(q\ge2\) that penultimate coefficient \(T^{q-1}\) is zero, so on the kernel the leakage vanishes. The limiting equations therefore have exactly the original ideal kernel. As all exponents now fit \(S-1=M\), G49A's actual finite-parameter argument proves original rank.
* \(q=1\), exactly one longer bin: \(\ell=d+2+\lfloor(d^2-1)/K\rfloor\) and \(M=K+d-1\). At \(K=d+2\), \(\ell=2d\), \(v=1\), hence no longer bin. At \(K=d+4\) and \(d\ge9\), \(\ell\le2d-1\), \(M=2d+3\), \(v\ge4\); at larger \(K\) when \(q=1\), \(\ell\) only decreases and \(v\) increases. Then \(dv\ge4d>2\ell\), so at least two longer bins. The only case is \(K=d+3\), already handled by exact chain coupling above.

Thus no narrow original full-rank condition remains. The existing finite-complement witnesses in the G51 packet supply \(d\le8\) (combined with their unbounded wide part at each such \(d\)).

## 4. Complete original private rank in the mixed narrow width

Write \(n=d+1\), \(r=Mn\bmod K\in[1,K-1]\), \(\lambda=\lfloor Mn/K\rfloor\), \(M=K+n-2\). At \(d\le8\) retain G51's existing full/private verification and large-\(K\) theorem. Assume \(d\ge9\).

If \(r+d\ge K\), the G51D augmented witness has full ambient rank \(K(\lambda+1)\). Its diagnostic \(D\)-rows ALL lie in the single last slot \(V\otimes z_*\). Project the ambient onto the quotient by that entire slot. All diagnostic rows disappear, leaving a surjective projection of **only the genuine original rows** onto \(V\otimes (\mathbb C^{\lambda+1}/z_*)\). This is precisely a valid private rank witness at length \(\lambda\), since the third vectors may be projected freely. Thus augmented saturation already implies the private rank, without crediting any diagnostic as a genuine row.

Suppose next \(r<K-d=K-n+1\), and let \(m'=\lceil K\lambda/n\rceil=M-\lfloor r/n\rfloor\). In the G49A private layout at length \(\lambda\), take \(d\) complete derivative bins of length \(m'\), and the final ordinary bin truncating at the end of the \(K\) columns if needed. There are precisely \(n=d+1\) nonempty bins because \(\lambda\ge n\), \(m'>\lambda\), and \(n m'-K\lambda<n\). Keep all \(M\) active independent middle labels and all \(M\) middle exponents for the G49A extraction (its interpolation uses all distinct slopes). Only the first \(m'\) third tests are used in the rank certificate, at the polynomial determinant roots; one may set the other \(z_i=0\) for the witness, and then perturb into genuine nonzero vectors without losing the minor. Hence the exponent cap after merging is \(M\), not \(m'\). The exponent sum is at most \(K+d=M+1\). If at most \(M\) the old witness applies. Otherwise all \(d\) cuts are split. Write \(m'=q\lambda+v\); every derivative bin has width \(q+1\) or \(q+2\) with \(\lfloor dv/\lambda\rfloor\) of the longer type. The proof of §3 with this ordinary truncation is unchanged: no longer bins or at least two longer bins allow the G51B merges; exactly one longer bin with \(q\ge2\) uses the short-short merge because the penultimate coefficient of the first short ideal block is still zero. The operator-rank proof checks only the independent complete derivative bins and the final ordinary bin is never merged.

There is no exceptional \(q=1\) with exactly one longer bin under \(r<K-d\). Indeed \(r\le K-n\) gives
\[
 m'\ge K(1-1/n)+n-1,\qquad
 2\lambda\le 2n+\frac{2n(n-2)}K.
\]
The inequality \(q=1\) would require \(m'<2\lambda\). If \(K\ge2n+1\), the first lower bound is at least \(3n-2-1/n\), while the upper bound is at most \(3n-2-(n-2)/(2n+1)\); these are in the opposite order since \(n\ge5\). At \(K=2n\), even \(n\) gives remainder zero, while odd \(n\) gives \(2\lambda=3n-3\le m'\). Thus \(K\le2n-1\), \(r<n\), and \(m'=M\). The first eligible integer \(K=d+2\) has \(r=3\ge K-d\), already excluded. At \(K=d+3\), \(\lambda=2d-2\), \(v=M-\lambda=4\), so \(dv>2\lambda\). For larger \(K\) with \(q=1\), \(\lambda\) only decreases and \(v\) increases, hence again at least two longer bins. This exhausts the private rank cases.

Combining §§3–4 with G51D, all three local ranks now hold for **every** genuine fractional \(M\ge K+d-1\) (wide \(M\ge K+d\) was already proved). This removes all the local private/original/augmented rank gates for mixed-count fractional sources in the regime covered by G51D. The common-functional/fixed-quotient conditions and arbitrary graph existence remain separate. No new finite calculations are used beyond the existing audited G51 complement.

G52 at commit a52095fc957caf167cc3f1208a099807e7cdf0a3 records an independent multiple-overlap route to the mixed narrow local ranks. No priority or new global shape is inferred from independently proving those ranks here. The quadratic and shared-label Cauchy arguments extend to thinner widths in DEEPER.md and SHARED_CAUCHY.md.
