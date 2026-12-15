# Complete second negative layer and higher unsplit offsets

**M+C.** In strict rectangular H3, **all** admissible formats with \(E=2L+2\) have actual full critical tangent rank. The layer is not restricted to large axes, even \(L\), or positive slack.

Put \(K=r-2c>0\), \(P=c-K\), \(\sigma=rL-cE=KL-2c\). Use [ORDINARY_Y2.md](ORDINARY_Y2.md) when \(a\ge5,L\ge17\), and \(2\lceil P/K\rceil\le L-2\). When that gate fails, \(L\) is odd and \(\sigma<K\); the [overflow proof](ODD_OVERFLOW.md) handles \(a\ge7,b\ge9,L\ge18\). In that proof the residue from each regular block is one genuine vector in the kernel of a triple source. Its two independent possible moves produce all linear functionals on the same shared receiver's two-space, so two different source blocks can eliminate a spill pair. This is not a budget-only assignment or an assumption that separately specialized vectors coincide.

To exhaust cases outside the two general proofs: \(a=4\) is void since \(r=2b-6<2c\). Smaller \(L\) automatically bounds both axes. For any odd overflow \(KL<r=(a-2)b-2a+2\), so \(K<a-2\), and \(\sigma=K(L+1)-r\) gives
\[
  (a-2-K)b=(K+2)(a-1)-\sigma,\qquad b\le(a-1)^2 .
\]
For \(a\ge7,b\ge9\), the overflow area bound is automatic because \((a-3)(b-3)-(L+7)=(a-4)(b-4)-12\ge0\). It follows that the exhaustive complement lies in \(5\le a\le9,a\le b\le25\). The exact integer enumeration in check_complement.py returns 17 formats. Their true shared derivative ranks are verified over GF(1009), and there is a separate GF(4) replay of the actual normal/Gale array covering all 17 plus six stronger geometric-gate controls (23 total). No rank observation is extrapolated outside these enumerated formats. The pinned exact small-grid bridge then applies to both general constructions and every residual witness.

**Further M.** [HIGHER_MULTIPLICITY.md](HIGHER_MULTIPLICITY.md) treats unbounded offsets \(Y=E-2L\ge2\) under its exact integer and geometric gates. In particular the divisibility \(Y\mid L\) automatically meets the ceiling allocation, including perfect slack. Its gated result is not a total proof for \(Y\ge3\).

This closes the second negative layer but neither general higher negative layers nor complete rectangular H3.
