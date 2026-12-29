# High-third charged floor on b≥16a for large a: the actual ordinary branch

Separate arithmetic strengthening of AOP-Arbitrary-MinAxis-Signed-Charged-High-Floor-b24a-20261230.md (the source geometry and signed criterion have independent PASS). Mathematical proof for audit, no Lean or numerical runs.

Let \(a\ge4000,\ b\ge16a\), in strict sorted three-factor balance with \(c>L=a+b-2\), \(r=\lfloor abc/(L+c)\rfloor\), \(E=ab-r,\ Q=E/L\). If \(1<Q<5/4\), the true \(r\)-tangent sum is independent. This only invokes the original **ordinary** charged geometry, not its seam branch.

Use \(n=a-2,\ f=E-L,\ d=E-b=n+f,\ x=d/b,\ e=n/b,\ u=Q-1\). The active case \(f=1\) is the already accepted actual normal-line theorem; strict balance forces \(f\ge1\). Assume \(f\ge2\). Then \(E/b=1+x=QL/b<(5/4)(17/16)=85/64\), hence \(x<21/64<1/3\), \(e\le1/16\). The physical contact assumptions of the old signed charged criterion hold (same strict balance test \(r-1\ge c\), \(r>E\), \(r-1\le(a-1)(b-1)\)), and \(c/L\ge a/(E/b)-1\ge64a/85-1\), so \(c>E,L\) and \(\alpha=1-L/c>.999\).

Use the literal TWO_FREE_OFFSETS §1 root (blob 5e9bbf2a5f5d6b1b8908ecf41bcf6b556f217201 at bc1d81d8fc7d682cf829aa767a37f898dbeffad2), \(n\) actual batches of size
\[
 T=\min(\lfloor(b-d)/d\rfloor,\lfloor(b-2d)/n\rfloor),\quad k=nT,\quad b_0=b-k .
\]
We have \(T\ge2\), \(b_0\ge2d\), and \(b_0\ge d+Tf\) since \(Td=T(n+f)\le b-d\). Thus the exact compatible costs are zero and the selected \(k\) true marked pair normal planes dominate by the existing theorem. No seam source or new general-position assertion is used.

The original signed charged criterion (CHARGED_SCHUBERT §1, blob 41bb82d1f6aee65b7ec7dcd90ec3c99fe2637c8c at the same ref) is \(ku<\max(Qu+1/\alpha,Q^2)\) under a true defect, with \(\nu+\sigma\ge1\) and \(\nu+\sigma w/L\ge1\). Its factor bounds are the same:
\[
 ku\ge \min\left\{\frac{nf}{d}\frac{1-2x}{1+e},
                    \frac{f(1-2x-e)}{1+e}\right\}.
\]
If \(x\le1/10\), then \(nf/d=nf/(n+f)\ge2n/(n+2)>1.99\), so \(ku>1.38\). The opposing maximum is at most \(\max(.11+1/.999,1.21)=1.21\), because \(u\le x\). If \(1/10<x\le1/3\), then both terms in T are at least \(1/(2x)\). The first is the elementary \(\lfloor1/x\rfloor-1\ge1/(2x)\) for \(1/x\ge3\). For the second use \((1-2x)/e-1\ge16(1-2x)-1\ge1/(2x)\), since \(15x-32x^2\) on \([.1,1/3]\) is concave with endpoint values \(>1/2\). With \(f/d=1-e/x>3/8\), 
\[
 ku=\frac{nTf}{L}\ge\frac{n(f/d)}{2(1+e)}>\frac{3998(3/8)}{2(17/16)}>700,
\]
far above both charged scalars (which are \(<2\)). Both cases contradict a defect. Thus this entire high-third branch uses the true ordinary geometric theorem with precisely its actual row conditions.
