# Concentrating the negative budget: one ordinary list per cluster

**M.** This is an individual sufficient theorem using the actual tangent model. It has no assumption on the Euclidean quotient of the negative budget. In strict long-third H3 write
\[
 L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ f(i)=i(L-i+1),\quad
 sL<E<f(s+1),\quad s\ge4,\quad c>L.
\]
Set \(W=s(s-1),\,Y=E-sL,\ \kappa=W+Y=E-f(s)<L-2s\). The following uses the packet and normalized bridge from NEGATIVE_BEYOND §§2,5, specializations and exterior arguments from DEEP_CLUSTER §§3–4, and the exceptional restrictions of MULTICAST §§1,3–5. See 2026-12-15/contact-planes-and-global-negative-peeling and bounded-gale-closure-and-extended-negative-routing at e4a9da0519249347ba7059daf27d2121e06b2634. The rectangle test is from all-equality-and-negative-transfer/NEGATIVE_TRANSFER at that commit. No numerical size threshold from those papers is taken as an input here.

## 1. Gate

Choose any positive integer \(m\) and put
\[
 v=\lceil cY/L\rceil,\quad x=vL-cY,\quad h=\lceil v/m\rceil,\quad m'=v-(h-1)m,
\quad K=\lceil mL/\kappa\rceil,\quad K'=\lceil(m'L-x)/\kappa\rceil,
\]
\[
     u=\lfloor\kappa/2\rfloor,\qquad N_0=r-Ks-m-\kappa-3.
\]
Use all of the following sufficient tests:
\[
\begin{array}{rl}
 (h-1)K+K'&\le c,\qquad 2\kappa<c,\qquad 6K+2u+1<c,\\
 a&\ge3s+m,\qquad s\kappa+9\le(a-s-m)(b-s-m),\\
 N_0&\ge4a-6,\qquad N_0>mL+2aK+b,\\
 f(2s)-E&>(K-2)\kappa+K .
\end{array}                                                        \tag{C}
\]
Then H3 holds. Here \(m\) counts exceptions, \(K\) bounds cluster size and \(x\) is a budget rounding, unrelated to contact dimensions and owner-quotient widths used elsewhere.

## 2. Concentration and a short-template packing

Use \(s\) owner labels per third-coordinate slice. Since \(r-sc=(cY+\sigma)/L\), \(\sigma=rL-cE\ge0\), there are at least \(v\) further labels. Use \(v\) for exceptions and always retain all \(r\) radial labels. The first \(h-1\) clusters take \(m\) exceptions, \(K\) owners and residual budget \(mL\) each. The last takes \(m'\) exceptions, \(K'\) owners and budget \(m'L-x>0\). For a cluster of \(k\) owners and budget \(b_*\), give the first \(k-1\) owners residual \(d_i=\kappa\), the last \(d_i=b_*-(k-1)\kappa\in[1,\kappa]\). All remaining owners are singleton clusters with no exception and \(d_i=0\). Thus the ordinary demands
\[
                P_i=\kappa-d_i
\]
sum to \(c\kappa-cY=cW\), with **at most one positive list per cluster**. A cluster with \(m_0\) exceptions has \(\sum d_i\le m_0L\). Give its exception labels third vectors with nonzero coefficients on the cluster and all two-by-two minors nonzero, as in MULTICAST §1.

Pair the odd lists arbitrarily. There are \(B_*\le c/2\) pairs; reduce each odd list by one and reserve one shared undirected edge per pair. One such edge gives one net test per endpoint, by the normalized calculation below. Each of \(c\) anonymous templates carries a free undirected unit and two ordinary pieces of arbitrary even lengths summing to \(T=W-2\). This is the genuine construction of NEGATIVE_BEYOND §2: after the unit, the half-lengths \(2,\ldots,s-1\) attain all subset sums except possibly 1 and its complement. For \(s=4\) the list \(2,3\) has precisely these holes, and \(2,3,4\) starts the induction for larger \(s\). The exceptional split uses two disjoint pairs with the remaining edges in the large piece, valid since \(s\ge4\). The free unit may have the sum of the two target vectors as direction. In each instance both orientations are genuine divided arm differences using one common choice of perturbed third vectors.

Give the \(c-B_*\) nonbridge free units to any lists, subtracting two per unit without making a list negative. This is possible by evenness and total remaining length \(cW-2B_*\ge2(c-B_*)\). Fill the remaining ordinary lengths with \(c\) templates of length \(T\), two pieces each, as follows. With \(p\) templates left there are at most \(p\) positive lists and their sum is \(pT\). If the smallest positive list is less than \(T\), finish it and take the complement of that tile from a largest list, whose length is at least \(T\). Otherwise fill an entire tile from a largest list; if there were \(p\) positive lists they all had length \(T\). Both steps preserve the induction, and every piece length is even.

At most \(u\) templates can supply ordinary tests to any one cluster because each incidence takes at least two directed units from its one list. Place the \(B_*\) bridges on distinct templates avoiding any ordinary piece at either endpoint cluster, greedily: \(c-2u>c/2\ge B_*\). Put the assigned ordinary free units on the remaining templates. Finally match templates bijectively to physical owner groups. A template must avoid as sources every ordinary recipient cluster and its paired partner, and both clusters joined by any bridge on it. This forbids at most \(6K\) sources: three ordinary recipients, or two ordinary recipients plus one bridge. A source is forbidden by at most \(2u+1\) templates. Their sum is less than \(c\), giving Hall by testing small and large subsets. In particular a bridge source supplies neither cluster's ordinary tests, and the two anchors in those clusters are not ordinary inputs to either. There is no requirement that a template serve only two ordinary recipients: the free unit is independent of its two pieces.

## 3. Exact fixed tests before the exterior pairs

On each owner write \(F_i\) for a dual matrix killing the two owner spans, all radials and its incoming ordinary tests. At each exception the two arms of the weighted sum of the matrices in the cluster must vanish. On a paired pair of clusters use the normalized bridge of NEGATIVE_BEYOND §5, with anchors \(\alpha,\beta\) chosen in the two endpoint owners. For bridge labels \(j,l\), set
\[
 x_j=x_\alpha+\tau z,\qquad y_j=y_\beta+\tau w'.
\]
Divide only the two endpoint radial equations there by \(\tau\). At zero the two directed shared tests separate as \(F_P(x_l,y_\beta)=0,\ F_Q(x_\alpha,y_l)=0\); the endpoint radials give \(F_P(z,y_\beta)=0,\ F_Q(x_\alpha,w')=0\). On every other owner retain the radial \((x_\alpha,y_\beta)\). The other fixed tests and the exceptional restrictions are unchanged. We can now work cluster by cluster in this specialized test; the proof for an unpaired cluster uses general data.

Fix its \(ks\) owner labels, \(m_0\) exceptions, and **only the incident labels** of the ordinary edges supplying the cluster. There are at most \(\kappa\) such incident labels: an undirected edge has two endpoints and costs two directed units, and at most one owner has a positive ordinary list. After the divided-difference limits, an ordinary equation uses just its two endpoints, so the other labels of that source group need not be fixed. If paired also fix the two bridge labels and partner anchor. There remain \(N\ge N_0\) exterior pairs.

Before the exterior tests each individual matrix space has dimension \(N+d_i\). After imposing separate vanishing of that matrix's arms at the \(m_0\) exceptions it has dimension
\[
              N+d_i-m_0(L-2s-m_0+1).                            \tag{2}
\]
Here is a direct verification of the dimension counts. Project out the owner's \(s\) marks and optionally the \(m_0\) exceptions on both axes. Ordinary cells lie in disjoint-label rectangles, one per incident source; its size \(l_j\le s\) counts the actual labels used. Their sum of squares is at most \(s\sum l_j\le s\kappa\). In the paired case add a padded size-three rectangle. On an endpoint it contains the other anchor and leaf diagonals, normalized radial and separated bridge test; on a nonendpoint it contains the two anchor diagonals, the off-diagonal and the leaf radial. The first and second vectors are generic after the indicated projections, with padding by auxiliary vectors when necessary. Clean matching makes these labels disjoint from the ordinary rectangles. Thus the sum-of-squares criterion applies by (C), since \(s\ge4\) and \(2s\le a-s-m\). Distinct required cells, including each used ordinary-source diagonal exactly once, are independent. Every further fixed radial is an independently general scalar test up to capacity. Before exceptional vanishing this leaves
\[
  (a-s)(b-s)-(r-N-s)-P_i=N+d_i.
\]
Upon the additional projection exactly \(m_0\) radial tests become automatic, giving (2), nonnegative by (C). These are separate generic statements on one irreducible space of fixed labels.

Consequently the map sending \(F_i\) to its \(m_0\) pairs of exceptional restrictions is onto the entire compatible space: each restriction vanishes on its own exception and the owner spans, and the off-diagonal evaluations at two exceptions agree when transposed between the two arms. Indeed these independent compatibilities give precisely the dimension drop in (2). For any two supporting owners, the weighted sum of their maps is onto the whole \(m_0L\)-space of exception outputs. To check this, in a common annihilator the first and second testing vectors at each exception belong respectively to the owner span plus the corresponding exception span, by testing against unrestricted values off these spans. Modulo the exceptions the two owner spans intersect trivially since \(2s+m\le a\le b\). Thus the testing vectors are combinations of exceptions alone. At each off-diagonal position \(j,l\) their coefficients satisfy \(\lambda_{ji}u_{jl}+\lambda_{li}v_{lj}=0\) for each of the two owners \(i\). The two-by-two weight minor is nonzero, killing both coefficients. This proves the assertion also in the presence of ordinary pieces from the same source at different clusters. Unlike the three-owner argument in MULTICAST, there is no term for an ordinary support in this compatible space, by the full rank computation (2).

## 4. Exterior incidence

An inactive singleton has \(d_i=0\); the \(N\) general exterior radials kill its \(N\)-dimensional matrix space. In an active cluster a singleton nonzero support kills its own \(s\) marks and at least one exception separately, impossible since \(E<f(s+1)\) even discarding one specialized radial. For support of size at least two with independent evaluations, the preceding joint rank costs \(m_0L\) before exterior labels. Each exterior second factor then costs the support size, giving relative projective dimension at most \(\sum d_i-m_0L-1<0\).

For precision, apply the exact exterior argument of DEEP_CLUSTER §4 to dependent evaluations. The genuine unaffected radial pairs exclude rank one since \(r-1>L\). As there, the generic kernel on fixed and exterior data is a linear bundle on a constant-rank open, hence exterior-label permutation symmetry gives one minimal dependent set at every exterior position. Let its size be \(j\in[2,K]\); evaluations are nonzero by spanning, and each exterior second factor costs \(j-1\) after retaining just this set. Discard the exceptional sum constraints for these upper bounds.

* If the ratios are constant, eliminate one matrix by \(j-1\) parameters. One of the other matrices now has rows and columns prescribed also on the eliminated owner's two spans. Its homogeneous freedom is at most \([N+E-f(2s)+1]_+\) by ignoring the one special radial and retaining the generic fixed radials. Indeed the homogeneous projection removes \(2s\) independent marks in each axis. By (C) this bound is at most \(N-(K-2)\kappa-K\); the latter is positive since \((K-2)\kappa<mL\). The other \(j-2\) matrices each cost at most \(N+\kappa\). Including the ratios, common projectivization and the exterior cost gives a strictly negative dimension. This is the only change to the constant-ratio estimate: count at most \((K-2)\kappa\) for the **other \(j-2\)** matrices, not \(mL\).
* If some ratio varies, it is pairwise distinct by exterior symmetry. DEEP_CLUSTER §4 applies unchanged: the two corresponding weighted first-form spaces have intersection at most one by the rank-four quadratic test (\(N\ge4a-6\)); on \(2(a-s)-1\) positions of full joint rank count the projective coefficients and at most \(b-2s\) degrees of freedom for the remaining two matrices. Using \(\sum d_i\le mL\) the relative projective dimension is at most
\[
        -N+mL+(j-1)(2(a-s)-1)+b-2s-1<0.
\]

This proves zero kernel separately at every ordinary cluster and at every normalized pair of clusters. The corresponding minors persist for general labels. These are nonempty opens on the same original irreducible pair space, so their finite intersection is nonempty. The exceptional third vectors and the divided ordinary crossed differences use the one matched template layout above. Reversing the limits, adjoining the radial arms and interpolating the nonzero maximal minor on \(\{0,\ldots,2abc\}\) gives the genuine rank and integer H3 witness.
