# A sum-of-axes closure for arbitrary normal dimension

**M.** In strict rectangular H3 let \(d=E-L\). For every \(d\ge9\),
the actual tangent map is onto if
\[
                         a+b\ge d^2-2d+2.
\]
There is no extra condition on the third dimension, parity, ceiling
slack, or Gale-support rank. In particular, the earlier one-sided
condition \(b\ge d^2-2d-3\) is sufficient but not necessary for
this proof. The remaining envelope for each \(d\) is a finite
triangle \(a+b\le d^2-2d+1\); its size grows with \(d\).

Put \(S=a+b\) and write \(E=md+s,\ 0\le s<d\).
The \(a=4\) case is the already proved four-row theorem.
For \(a\ge5\), \(E=S+d-2\ge d(d-1)\) gives \(m\ge d-1\).
Also \(b\ge S/2\ge3d\), so \(d\le b-2\) and
\(u=\min(a-3,b-d-1)\ge2\). The exact Gale budget
\(rd\le(r-c)E\) holds throughout. We now check sufficient dimension
conditions for genuine actual normal-space constructions.

- If \(s=0\), one-row normal-sum packing works.
- If \(s=1\), use the overlapping-group remainder-one theorem.
  Its condition \(m+d\le b\) follows from
  \(m\le(2b+d-2)/d\) and \(b\ge3d\).
- If \(s=2\), use the sparse arbitrary-remainder theorem with the
  freed graph coordinate. Its graph hypothesis \(a\ge s+3=5\)
  is automatic. Put \(v=d/\gcd(d,2)\) and \(q=2/\gcd(d,2)\).
  The overlap size is at most \(m+d+1\le b\), using
  \((d-2)b\ge d^2+2d-2\).
  For stabilization it suffices that
  \[
     ab-2E\ \ge\ \binom{2d}{2}-1 = 2d^2-d-1:
  \]
  indeed \(vm\le E-2,\ q\le2\).
  Since \(ab\ge5(S-5)\), the left side is at least
  \(3S-2d-21\ge3d^2-8d-15\), exceeding or equaling the
  required bound by \(d^2-7d-14\ge0\) for \(d\ge9\).
- If \(s\ge3\), use the bilinear receiver theorem: \(B=m\)
  since \(u\ge2\), and writing \(d-s=qs+j\) gives
  \(s+j-1\le d-1\le m\) and \(mu\ge s\).
  Its label capacity \(1+m\lceil d/s\rceil\le b\) follows
  from \(\lceil d/3\rceil\le(d+2)/3\) and
  \((d-4)b\ge d^2+3d-4\); the latter follows from \(b\ge3d\)
  by \(2d^2-15d+4\ge0\).

These are previously proved Gale injectivity constructions at
actual generic marks, so each certifies the original tangent rank,
followed by the established maximal-minor integer-grid interpolation.
This result has no upper bound on \(d\); it does not cover all
small sums when \(d\) increases. In particular it is not a
finite reduction of the whole conjecture, only one per fixed \(d\).
