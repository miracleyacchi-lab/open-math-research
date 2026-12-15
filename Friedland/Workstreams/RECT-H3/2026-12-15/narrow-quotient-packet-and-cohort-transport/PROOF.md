# Concentrated genuine predecessor packets at fixed small bin width

**M.** Consider strict rectangular H3 with \(E=2L+Y\), \(Y\ge5\), \(L=Yu+v\), \(u\ge5,\ 0\le v<Y\). This includes **every** short axis \(a\ge5\). Put \(K=r-2c\), \(P=c-K\), \(\sigma=KL-Yc\). Then H3 holds under either of the following:
\[
  c\le Ku,\qquad\text{or}\qquad
  c=Ku+j,\ j>0,\quad
  j\left\lfloor\frac{Y-v}{2}\right\rfloor
       \le (K-j)\min\left(u-2,\left\lceil\frac v2\right\rceil\right).              \tag{C}
\]
There is no restriction on the incoming multiplicity per high receiver beyond (C). In particular, all remainders \(v\le2u-4\) are covered, regardless of slack, with \(u\) allowed to be constant while \(Y\) grows. The opposite extreme \(v=Y-1\) is automatically covered also. This removes the former requirement \(u\ge\max(5,\lceil Y/2\rceil+2)\) on this domain and includes \(a=5\). It is not all H3.

## 1. Real packets; exact routing capacity

The critical ceiling gives \(K>0\) and \(\sigma\ge0\). Moreover \(r\ge3L-15-Y\) (minimize \(ab\) at fixed \(L\) using \(a\ge5\)); \(L\ge5Y\) gives \(r>L\) and \(L-3Y-3\ge7\), whence \(r(L-3Y-3)>7L\), \(c>(r-1)L/(2L+Y+1)>3r/7\), and \(P>2K\). Use \(P\) actual pairs and \(K\) actual triples on the \(c\) distinct third basis vectors. In ordinary assignment \(k_*\le u-1\), so the bin target dimension is \(\le L-Y\). In overflow the \(j\) high bins have \(u\) receivers each and the remaining \(K-j\) bins have \(u-1\). Each pair sends its **two literal ordered cross rows** to its internal successor (the original true derivative factorization).

Let \(d_0=\lfloor(Y-v)/2\rfloor\). Choose \(d_0\) packets per high bin, **all entering one designated receiver** there. Condition (C) permits distinct donor slots in the low bins, at most \(\min(u-2,\lceil v/2\rceil)\) from each. Every packet is redirected whole, providing two true cross rows to its designated target. A low donor loses a distinct original successor constraint; this gives dimension \(Y+2\) at the orphan receiver. At the designated high receiver the new dimension is \(Y-2d_0\ge1\), with \(d_0+1\) distinct predecessor grids; all other high receivers retain dimension \(Y\). Distinct target variables remain separate in the actual derivative. The high deficit is \(Y-v-2d_0\in\{0,1\}\), and each low deficit is \(2m-v\le1\) for its number \(m\) of redirects. All bins retain an unchanged receiver. Total surplus is enough for every remaining scalar deficit by the identity \(\sigma=Kv-Yj\ge0\). If \(v\le2u-4\), (C) holds because \(j(Y-v)\le(K-j)v\); if \(v=Y-1\) its left side is zero.

## 2. Reusable geometry for multiple predecessor grids

In one inverse local bin let \(f\) count its genuine fixed pair/source and external predecessor labels. For high bins \(f\le2u+Y+3\); for a low-to-high probe add the four unchanged private external labels and \(f\le2u+5\). After an owner quotient a receiver with \(d\) predecessor pairs has their independent **second** two-spans and individually independent first two-spans. Its exact form-system dimension is \(r-f+Y+2-2d\): the counted \(f-2-2d\) scattered radial tests are independent modulo its grid sum in the owner quotient. For \(a\ge6\) the first 2-spans are pairwise disjoint, so a rank-one vector cannot mix grids with distinct second support. For \(a=5\) every two first planes in the three-dimensional quotient meet in one line and any three have zero intersection. Thus a rank-one mixture comes only from two such grids, over their common first line, adding only a first projective plane (including the owner lift) of codimension two. A single scattered atom is handled one-sidedly: mod out all predecessor second spans, fixing the atom's first line, which is outside every pred first 2-span; on each separate second block a correction to its rank-one product would then need that same first line, impossible. Multi-atom exclusion is the standard independent-small-support and surjective-large-support rank-one incidence. Its coefficient/structured count is at most \(f+2d-3\le f+Y-2\).

For an owner quotient and a test pivot, remove the actual test radial if it projects to zero. Each surviving predecessor block still has the required individual first rank and separated second supports. The count of independent scattered/structured entries is at most \(f+2d-2\le f+Y-1\); the same bound pays the projection deleting the three source **second** directions in order to prescribe its full source compatibility grid (the source diagonal centers lie in the deleted support). For clarity, the area inequalities are
\[
 (a-4)(b-4)\ge L-7\ge 2u+Y+3,\qquad
 (a-3)(b-3)-(a-4)(b-4)=L-5\ge Y,
\]
\[
 (a-2)(b-5)-(a-4)(b-4)=2b-a-6\ge Y.
\]
For the first inequality minimize at \(a=5\) for fixed \(L\), then use \(u(Y-2)\ge Y+10\). The others follow from \(L\ge5Y\), \(a\le b\), \(b\ge(5Y+2)/2\). The second-axis counts \((2d\le Y+1)\) also leave room for the owner, source and test axes. Compatibility uses only one-sided projection, not joint first-space independence of all grids. The only exceptional receiving pivot in a bin is the successor of that pivot's own pair if it stays in the bin; its own block loses its two true ordered rows through the pivot, while every other predecessor block survives. This is the same conditional \(L-6\) loss vs \(L-4\) as in the pinned packet proof. All Hall tests use individual multiplicity at most \(Y+2\); two ordinary images span \(L\).

## 3. Exact integral inverse span for all axes

The relevant selected-count is \(t\le L-Y+1\) (the extra low probe uses just its slack number of forms).
- **\(a=5\).** Then \(t\le b-1\). Away from the first owner/atom/grid caps, each row family evaluates to the annihilator of its owner second two-span, so any two span full \(b\). On a generic predecessor 4-label divisor only that one family is weak with evaluation dimension at least \(b-4\): different grid supports cannot coincide since each donor used one outgoing edge and internal cycles have length at least four. Mixed two-grid caps are codimension two. A dependence with two ordinary groups imposes \(b\) conditions vs at most \(t-1\) coefficient parameters; otherwise there are at most two groups costing \(b-4\) vs at most \(2(Y+2)-1\) parameters along a generic divisor. Since \(b\ge5Y-3\), the latter inequality is strict. Thus first-row rank is full off codimension two. The integral projective kernel bundle there has the exact chosen bilinear vanishing span, by extending its rational row-combination coefficients across codimension two (Hartogs).
- **\(6\le a\le Y+4\).** Here \(b\ge4Y-2\ge2(Y+2)+2\). If \(t<b\), the same projected argument works, since all exceptional first grid caps already have codimension two. If \(t=b+d'\), then \(0\le d'\le a-Y-1\le a-6\). Use the pinned rectangular maximal-minor projected-component proof. Its hypotheses apply with arbitrarily many disjoint second grids: each still has a distinct first 4-label support with only a single weak family on its generic set; intersections and all other exceptional supports have projective dimension \(\le2\), and the rank-drop locus in any such 3-dimensional grid cap is proper by its single-weak-family Hall test. The ordinary right kernel and corank incidence bounds, expected grade, and torsion-free degree-one cokernel are unchanged. Thus the chosen integral component has exact bilinear span even if the whole section does not.
- **\(a\ge Y+5\).** Use successive mobile Bertini. Each first/second finite base support contains at most the owner and one predecessor group or one extra atom; a donor belongs to only one predecessor group. The three-ordinary-bases lemma therefore stays valid with several grid choices. Singleton previous-force bound \(b+Y+1-t_0\), pair bound \(2Y+9-t_0\), and higher finite strata give codimension at least two, since \(a\ge Y+5,L\ge5Y\). The undistinguished prior bounds increase by at most one. Gradient Hall gives two extra gradients and thus a mobile image of dimension two. Generic smoothness and Koszul give integral exact span.

All source/receiver reverse ranks are computed on these actual selected systems. In a high bin there are at least four unchanged receivers, and every low receiver has at least \(Y\) forms. Split fixed routes with at least two unchanged high groups on each side (or two groups on each side in a low bin); when an unchanged high receiver is varied, at least one fixed group per mover still supplies three freely assignable columns. The six overlap constraints therefore remain full uniformly for every pencil ratio. Stationary and individual moving-pivot list restrictions follow from the repeated Hall test above. This is exactly the true common-extension setting, including exact scalar deficit one.

For the high-pencil dependent-radial lemma use the **dense integral open** of the chosen \(X\) away from the base of its common homogeneous source subspace \(H_0\). The usual generic gradient Hall test shows that this system's evaluation map on \(X\) has dimension at least two: the homogeneous gradient image \(L-6\) is available after the source and generic pivot quotient; its combination with one ordinary family need only supply that family's at most \(Y+2\) gradients and the two extra homogeneous tests, and two ordinary families already span \(L\). For projected components the ordinary nonbase universal incidence is irreducible and the family of graph components has its full dimension, so these generic gradient conditions hold on the projected component itself. Thus the open is nonempty and the projective evaluation is nondegenerate in the space of restrictions. Each \(U_G(\lambda)\) has no base there because it contains \(H_0\); the sampling codimension-two lemma applies **on this open**, so no full-section base dimension assumption is necessary. Those free raw points still have the exact span needed for all extension tests.

For an external unchanged receiver, choose only \(s\) probe forms for a low surplus of dimension \(s\). As in the original exact proof, its genuine \(Y\)-dimensional receiver space contains those \(s\) forms after the common radial restrictions. Thus its map on the low slack is injective. Finish the actual independent scalar-deficit couplings by the uniform high pencils and genuine extra source weights as in the pinned packet proof. Their true rank opens intersect and the real tangent deformation minor and integer-grid interpolation finish.

## 4. Explicit scope separation

The family \(Y=11m+1,\ (a,b,c)=(5,55m+3,70m+1)\), \(m\ge1\), is strict admissible. It has \(L=5Y+1,\ u=5,\ v=1,\ K=14m,\ j=1,\ \sigma=3m-1\). It has genuine overflow, satisfies (C), and lies outside the earlier published \(a\ge6\) packet gate as well as any requirement \(u\ge \lceil Y/2\rceil+2\) for large \(m\). This is an exact application, not a search.

The new method is not sufficient everywhere. For instance, fix an integer \(U\ge5\), take \(a=2U+1\), and let \(b\) be a sufficiently large positive multiple of \(U\). Put \(c=(U-1)L\). Then \(r=(U-1)ab/U\) exactly, \(E=ab/U=2L+Y\), \(Y=b/U-2(2U-1)\), and \(L=UY+v\) with \(v=4U^2-1\). For \(Y>v\), the canonical quotient is \(u=U\), \(K=(U-1)Y\), \(j=(U-1)v\), and \(\sigma=0\). Strict admissibility follows directly for large \(b\). Condition (C) fails since \(v\lfloor(Y-v)/2\rfloor>(Y-v)(U-2)\) for all sufficiently large \(b\). These are honest stress formats **outside this routing proof**, not claims of deficient tangent rank or counterexamples to H3.

## Further narrow regimes, with separate proofs

* [Medium width, including \(u=3\)](MEDIUM_WIDTH.md) proves all true
  overflows at \(Y\ge11,u\ge3\) under the sharper exact donor count
  \(j\lfloor(Y-v)/2\rfloor\le(K-j)\min(u-1,\lceil v/2\rceil)\).
  A former low bin may exhaust its predecessor donations; an orphan
  receiver's genuine \(Y+2\)-space then replaces the unchanged probe
  target. Incoming blocks are distributed over \(u-1\) high receivers.
* [Small remainders down to \(u=2\)](SMALL_REMAINDER.md) treats all axes
  under its explicit \(Y\ge12,\ b\ge Y+8\) gate and exact routing test.
  In particular it handles \(v=2\) at \(L=2Y+2\), even at \(a=5,6\).
  At the three bad high-pencil ratios, the fixed modified receiver
  supplies the two genuinely missing compatibility cells.
* [Cohort anchors at \(u=1\)](U_ONE_COHORT.md) handles the stated cohort
  axis gates for all leading multiplicities. The \(s(s-1)\) intrinsic
  crosses are retained and supplemented by exactly \(Q=q-s(s-1)\) raw
  anchors per donor. For each output coordinate, shared-donor couplings
  form an oriented path and hence an actual triangular system. This
  includes its perfect fractional rays with \(Y\) proportional to \(L\)
  and much larger than \(a\), including unbounded leading \(n\).

These are analytic tangent-rank results with explicit domains. The
formulas complementary to these domains represent limits of the
listed constructions, not deficient examples of the original tangent
problem. No claim of unconditional H3 is made.
