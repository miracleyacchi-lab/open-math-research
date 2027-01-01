# Fourier local clusters and one fewer star center: a sharper arbitrary-gap lower gate

Mathematical proof; no Lean claim, no priority assertion. This extends the audited arbitrary-residue clustered proof (its PROOF.md, companion directory aop-fourfactor-arbitrary-residue-clusters-20270101). All split tangent definitions, identities (1),(2),(3), lifting criterion and upper proof are inherited unchanged. Here m=k−1 and y=m−1=k−2, for k≥3; the lower rank is \(r_-=2b+k-2\).

## The improved unconditional range

For all k≥3 and
\[
 b\ \ge\ m\bigl(m+\lfloor m/4\rfloor+1\bigr),\qquad m=k-1,
\]
the Segre format (2,2,b,b+k) is nondefective at every secant rank. There is no divisibility or residue constraint. The other already established ranges remain in force. The proof uses the upper-rank theorem for all b≥k and the sharpened lower rank below. The arithmetic gives \(k^2-1<S=2b+k+1\), since b≥m²; hence the true adjacent critical ranks are the two used here. The improvement is from the sufficient b≥2m² to b≥m(m+⌊m/4⌋+1)≈1.25m², with a still sharper residue-dependent gate described below.

## 1. Only m distinct regular-cluster centers are needed

Continue with exactly the same y stars, \(T_l=-l,\ h_{*l}=g_l+l g_{y+1}\), group parameters \(\rho_G\) and Vandermonde v_l(G) and ε=1/2 from the previous clustered lower proof. Suppose there are at least m regular clusters, each one point per group, with distinct positive centers z_1,…,z_m chosen so that
\[
 \left|\varepsilon\,P(0)/\prod_l(-T_l)\right|>\max_l|T_l|,
 \qquad P(z)=\prod_{j=1}^m (z-z_j).
\]
For example take z_j=100j. This inequality refers only to rational choices, and implies the required algebraic nonvanishing over any characteristic-zero field. The exact star row independence proof needs m centers, not m+1.

On the regular ξ coordinates at the clustered coefficient limit, suppose a combination of the star radial rows and star-core derivative rows vanishes. Its associated rational function for group G is
\[
 f_G(z)=\sum_l A_l v_l(G)(T_l/z-\varepsilon)+
 \lambda_G\sum_{l,h}B_{lh}v_h(G)/(z-T_l).
\]
It vanishes at the m distinct centers. Multiplying by \(D(z)=z\prod_l(z-T_l)\), of degree m, gives a numerator of degree ≤m, so \(D(z)f_G(z)=C_G P(z)\). Comparing its degree-m coefficient and its value at zero gives
\[
 C_G=-\varepsilon\sum_l A_l v_l(G),\qquad
 \prod_l(-T_l)\sum_l T_l A_l v_l(G)=C_GP(0).
\]
Eliminating C_G shows that for every group G,
\[
 \sum_l v_l(G)\left(T_l+\varepsilon P(0)/\prod_h(-T_h)\right) A_l=0.
\]
The Vandermonde columns are independent, and the displayed coefficient for each l is nonzero, so A_l=0. Then all C_G=0 and every rational function is zero identically. Its partial-fraction residues at T_l give \(\lambda_G\sum_h B_{lh}v_h(G)=0\), hence B=0. Thus the star rows are independent on the regular ξ coordinates. Ordinary derivative rows from regular clusters have zero ξ there, and those from any nonregular cluster have disjoint supports after coefficient rescaling; the same lower lifting applies if each nonregular cluster has independent ordinary derivative rows.

The central right-exterior Vandermonde argument uses only the regular clusters and needs just two points in every group with different t_i, so m regular centers are more than enough. Independence of q_j and w_j, and the full right-core kernel description, also still use only the regular-group data plus the distinct slopes at actual small δ. The nonregular points are free to use arbitrary local v_l(i),d_i,λ_i; this does not change the argument since the claims tested using group labels are tested on regular points alone.

## 2. Special local cluster with roots of unity

Let n be the size of a nonregular cluster. Work over an algebraically closed characteristic-zero field, choose a_i to be the n distinct n-th roots of unity, \(t_i=z+\delta a_i\) with a center distinct from all other centers. Let its base-plus-extra marks \(d_i\in H'=\langle g_1,\dots,g_m\rangle\) have coefficient vector \((a_i,a_i^2,\dots,a_i^m)\). Choose a positive exponent p<n, set \(\lambda_i=a_i^p\), and choose a set \(I\subseteq\mathbb Z/n\mathbb Z\) of y=m−1 distinct exponents. The local v_l(i) are \(a_i^\ell\), one for each \(\ell\in I\). They occupy the same y star B vectors as the regular group Vandermonde coordinates, but use these new entries on the special cluster.

For δ≠0 small, formula (2) of the previous proof, multiplied by \(\delta/((1-\varepsilon)(t_j-T_l))\), has at the finite coefficient limit δ=0 the local rows
\[
  \sum_{i\ne j} a_i^\ell
       \frac{\lambda_j-\lambda_i}{a_i-a_j}\,\beta_i(d_j-d_i)
       \qquad(j=1,\dots,n,\ \ell\in I).
\]
No contributions from other clusters survive. These are true limiting ordinary derivative rows of the same tangent family, not synthetic rows.

An arbitrary dependence among these n y rows has coefficients \(r_{j,\ell}\); define \(R_j(x)=\sum_{\ell\in I}r_{j,\ell}x^\ell\). Its annihilation on the hth component of β_i, h=1,…,m, gives
\[
 \sum_{j\ne i}(\lambda_j-\lambda_i)R_j(a_i)
          (a_j^h-a_i^h)/(a_i-a_j)=0.
\]
Using the divided-difference identity
\((a_j^h-a_i^h)/(a_i-a_j)=-\sum_{q=0}^{h-1}a_j^{h-1-q}a_i^q\)
and successively h=1,…,m eliminates lower powers. The zero diagonal terms can be included since \(\lambda_i-\lambda_i=0\). We obtain, for each i and each h′=0,…,m−1,
\[
 \sum_j (\lambda_j-\lambda_i)R_j(a_i)a_j^{h'}=0.
\]
Set \(F_{h,\ell}=\sum_j a_j^h r_{j,\ell}\) with h taken modulo n. Since \(\lambda_i=a_i^p\), equality at all n roots gives
\[
 \sum_{\ell\in I}F_{h+p,\ell}x^\ell
   =\sum_{\ell\in I}F_{h,\ell}x^{\ell+p}\pmod{x^n-1},
 \qquad h\in H_0=\{0,\dots,m-1\}. \tag{F}
\]
Thus for h∈H_0, each \(F_{h,\ell}\) with \(\ell+p\notin I\) vanishes; each \(F_{h+p,\ell}\) with \(\ell-p\notin I\) vanishes; and if \(\ell,\ell+p\in I\) we have \(F_{h,\ell}=F_{h+p,\ell+p}\). If all F vanish, the n×n Vandermonde transform in the j index gives every r_jℓ=0, proving ordinary row independence.

### A. Negative residue clusters, sizes 2m−2 or 2m−1

Use n=2y or 2y+1, p=y, \(I=\{0,\dots,y-1\}\). The I and I+p exponent sets are disjoint; \(H_0\cup(H_0+p)\) is all indices modulo n (H_0={0,…,y}). Equation (F) immediately forces every F=0. Thus both cluster sizes have full ordinary row independence. They give one negative residue −2 or −1 relative to two size-m regular clusters.

### B. Half residue cluster, size m+⌊m/2⌋

Put p=⌊m/2⌋ and n=m+p; m≥3 so p≥1. Choose I of size m−1 with maximal run length two along the permutation \(\ell\mapsto\ell+p\) of \(\mathbb Z/n\mathbb Z\). Concretely:

* if m=2p (n=3p), cycles have length 3. Use any two successive positions in each cycle, then omit one chosen position overall; this leaves 2p−1 indices and runs of length at most two;
* if m=2p+1 (n=3p+1), the permutation is one cycle because gcd(p,3p+1)=1. Along \(\ell=jp\bmod n\) include positions j=1,2 modulo 3 for \(0\le j<3p\), and omit the final j=3p. This leaves 2p indices and runs of length at most two.

The missing h-indices \(H_0^c\) form the interval m,…,m+p−1 of length p. Among any three successive h-indices along the step p modulo n, at most one lies in this interval: differences p and 2p modulo n, in either orientation, are at least p in ordinary circular distance, whereas two members of the interval differ by at most p−1.

For each run \(\ell_0,\ell_0+p,\dots,\ell_0+(a-1)p\) in I (a≤2), and any starting h_0, consider the a entries \(F_{h_0+jp,\ell_0+jp}\) for j=0,…,a−1. Equation (F) gives a left zero boundary if \(h_0-p\in H_0\), each internal equality edge j→j+1 if \(h_0+jp\in H_0\), and a right zero boundary if \(h_0+(a-1)p\in H_0\). There are a+1≤3 consecutive possible conditions, at most one missing. If none or only a boundary is missing, all entries connect to a zero boundary. If an interior edge is missing, both boundaries remain and each component connects to one. In either case all a entries vanish. Every F entry is in some such run with some starting h_0, so all vanish. This proves full ordinary row independence for the half-residue cluster.

All these choices are legal over characteristic zero. The n-th roots of unity are used only to witness a nonzero minor; if rational coordinates are wanted, the resulting nonzero minor of the original tangent matrix is a polynomial with rational coefficients in the ordinary point coordinates and hence also has a rational specialization. More explicitly, each chosen δ is a rational parameter outside a finite bad set, and polynomial openness also allows replacing the local algebraic tuples by rational tuples preserving the proven rank. No rational ordering of the roots of unity is needed; distinct positive rational centers and small parameter exclude cross-cluster coincidences by finite nonvanishing.

## 3. Assemble every residue at lower cost

A size-m regular cluster costs one quotient-block count. Write \(b=mL+s\), 0≤s<m. We may use any combination of the following nonregular clusters; all other ordinary indices form regular clusters:

* positive adjustment u (1≤u<m) by the previous residual cluster of size \(mu+u\) (u/u+1-per-group, u distinguished points), independent by equations (5),(6) there; its size accounts for u quotient blocks plus residue u;
* negative adjustment t (positive) by q=floor(t/2) clusters of size 2m−2 and e=t mod2 of size 2m−1; their total size is \(2m\lceil t/2\rceil-t\);
* half adjustment p=floor(m/2) by a single size-m+p Fourier cluster.

We need at least m regular clusters. Let p=floor(m/2). When s=0 use all regular clusters. When \(0<s\le p\), either use positive adjustment s (losing s quotient blocks), or one half cluster plus negative adjustment t=p−s (losing \(1+2\lceil(p-s)/2\rceil\) quotient blocks, since their total size is \(m(1+2\lceil(p-s)/2\rceil)+s\)). The minimum loss is ≤min(s,p−s+2).

When \(p<s<m\), either negative adjustment t=m−s (losing \(2\lceil(m-s)/2\rceil-1\) quotient blocks because total size is \(m(2\lceil(m-s)/2\rceil-1)+s\)), or one half cluster plus positive adjustment u=s−p (losing 1+s−p quotient blocks). The minimum loss is ≤min(m−s,1+s−p). These exact residue-dependent formulas apply without further assumptions. Over all residues the maximum of the first bound is ≤floor((p+2)/2) and of the second is ≤floor((m−p+1)/2); each is ≤floor(m/4)+1. Thus if \(L\ge m+\lfloor m/4\rfloor+1\), we can always leave m regular clusters. The stated threshold on b guarantees this, and the rank arithmetic was verified above.

At the common clustered parameter limit, all ordinary derivative rows split by cluster and are independent on their local β variables, by the unchanged regular, positive residual, and new Fourier proofs. They have zero regular ξ components. Star rows are independent on those very regular ξ components by Section 1. Therefore the full augmented first derivative row matrix including star radial rows has independent rows at the finite coefficient limit, and so at sufficiently small nonzero parameter. The previous split block proof yields independence of all r_- full affine tangents. The new upper theorem yields fullness of r_+, and all ranks follow.

This records a lower gate improvement only. The range where k is yet larger so that \(k^2-1\ge S\) needs the true critical rank shifted farther below 2b+k−1; the present cluster construction alone does not settle that range.
