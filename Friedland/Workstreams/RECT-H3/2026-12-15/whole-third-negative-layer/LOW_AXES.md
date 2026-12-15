# Third negative layer: low-axis ordinary allocation

Put \(Y=3\), \(K=r-2c\), \(P=c-K\) and \(k_*=\lceil P/K\rceil\). For \(E=2L+3\) the actual tangent map is onto under either gate:

1. \(a=5,\ b\ge14,\ 3k_*\le b-1\);
2. \(a\ge6,\ L\ge22,\ 3k_*\le L-3\).

The \(a=4\) layer does not occur: \(r=2b-7<2c\), but \(KL\ge3c>0\).

In both gates \(P>2K>0\). Indeed \(c>(r-1)L/(2L+4)\) by the strict lower ceiling inequality; this exceeds \(3r/7\) once \(r(L-12)>7L\). In (1), \(r=3L-18\) and \(L\ge17\) give that inequality, already \(33(17-12)>7\cdot17\). In (2), \(ab\ge6(L-4)\) gives \(r\ge4L-27\) and \(L\ge22\), so it follows as well. The differences increase in \(L\) on these intervals. With \(2\le k\le k_*\), the internal cycles are genuine and have \(f=2k+3\) fixed labels. In both cases \((a-3)(b-3)\ge f\), \((a-2)(b-5)\ge f-3\) and \(b\ge8\): for \(a=5\) use \(f\le 2(b-1)/3+3\); for \(a\ge6\) use \(b\ge12\), \(L\le2b-2\), \(f\le2L/3+1\), \((a-3)(b-3)\ge3(b-3)\) and \((a-2)(b-5)\ge4(b-5)\). Thus the exact receiver-system base and one-pivot freedoms of the pinned internal-cycle proof apply. The generic initial triple conormal is zero because \(r-3\ge(a-3)(b-3)\).

Choose three independent sections per receiver. At a receiver's one owner pivot the other systems are ordinary except its successor, whose projected dimension is \(L-6\). Hall–Rado gives independent restrictions: a subset with at least two ordinary families spans \(L\); any other subset has at most six sections and enough individual dimension. At the stationary source all systems are ordinary, with the same independence. Distribute the receiver groups between the moving pivots, with at least one group each. Six independent compatibility tests are feasible: three sections of one group on the first side give two independent stationary-edge tests and one moving-edge test; three on the second give the other two stationary-edge tests and the other moving-edge test. The six crossed cells of each section are freely prescribable by the one-sided quotient in the pinned proof, independently for different sections. The common-extension dimension is at most \(ab-(3L-3)+3k-6\le r-3\), and at most \(r-f\) after fixed non-source radials. Stationary independence makes the extension space disjoint from the selected span.

In (1) [the projected principal component](PROJECTED_COMPONENT.md) supplies the common integral radial-sampling locus and exact span. In (2), use successive mobile Bertini as audited in the second negative layer, with three copies per family. After \(t_0\) internal generic sections and before the next one from family \(j\), a forced region of \(I\) systems including \(j\) forces at most \(3|I|-1\) earlier equations. Its generic dimension is bounded by \(b-t_0+2\) for \(|I|=1\), by \(6-t_0+3|I|-1\le20-t_0\) for \(2\le |I|\le5\), and by zero otherwise. As \(a\ge6,L\ge22\), these bounds have codimension at least two in the current expected dimension \(L-t_0\ge4\). Hall–Rado supplies the \(t_0\) previous gradients and two additional gradients from family \(j\) at a general nonbase point conditioned to lie on the sections. No family occurs more than four times; each image is \(L-4\) and two distinct images sum to \(L\). This witnesses a mobile image of dimension at least two on the dominant nonbase incidence, so apply irreducible Bertini successively. Generic smoothness off the bases and complete-intersection Koszul give exact bilinear span. This is the same common radial-sampling input required to realize receiver normal spaces and kill all compatible actual common extensions. The fixed-bin rank opens intersect in the genuine raw factors. Invoke the genuine shared derivative and small-grid bridge.

## Finite complement arithmetic for \(a=5,6\)

For \(a=5\) the exact critical interval is
\[
 \tfrac32 b-8+\frac{50}{2b+10}< c\le
 \tfrac32 b-\frac{27}4+\frac{135}{4(2b+9)} .
\]
At even \(b\ge22\) its only integer is \(c=\frac32 b-7\), with \(K=5\); at odd \(b\ge65\) it is \(c=\frac32 b-\frac{15}{2}\), with \(K=6\). Substitution gives \(3\lceil P/K\rceil\le b-1\). Inspect at most \(b\le64\) outside these tails.

For \(a=6\), ordinary-budget failure means \(\sigma<Kv\), \(v=L\bmod3\), since \(3P=K(L-3)-\sigma\). In particular \(\sigma<2K\). The identity
\[
 [3(a-2)-2K]b=(K+3)(2a-1)-2\sigma
\]
then has a strictly positive right side. At \(a=6\) this requires \(K\le5\), so the positive coefficient at left is at least two and \(b\le(5+3)11/2=44\). The other possible failure \(L<22\) also gives \(b\le44\). These are exact bounds on the analytic exceptions, not a finite proxy for the theorem.
