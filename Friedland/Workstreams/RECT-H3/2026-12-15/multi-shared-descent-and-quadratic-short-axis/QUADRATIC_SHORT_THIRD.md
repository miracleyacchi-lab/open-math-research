# All short-third gaps above one quadratic width

**M using the archived small-width H3 theorem.** Let \(a\ge20000\) and let \((a,b,c)\) be any strict H3 format with \(c<a+b-2\). If
\[
                  b\ \ge\ \left\lceil a^2/2+3a\right\rceil ,
\]
then the original critical tangent space has full rank; the bounded integer grid witness follows. There is no further parity, gap, corank, or Gale-rank hypothesis.

Put \(s=c-b\), \(\delta=a-s-2\in[1,a-3]\), \(D=2a-\delta-4\), \(P=aD\delta\), \(S(b)=2b+D\), and write \(\lambda(b)=a(2b-\delta)/4\). The exact real critical rank is \(\lambda(b)+P/[4S(b)]\). At the target define the *actual budget residue* \(J=4(R-\lambda(b))\in\mathbb Z_{>0}\); it is not necessarily the least positive residue modulo four. Define \(r_0(B)=\lambda(B)+J/4\) for every earlier width \(B\equiv b\pmod2\). This is integral and \(r_0(B+2)=r_0(B)+a\). The assumptions give
\[
 J<4+\frac{P}{S(b)}
 \le4+\frac{a(a-2)^2}{a^2+6a}\le a-2,\qquad
 J<4+2\delta.
\]
Thus \(J\le a-3\), \(J\le2\delta+3\), and the literal [multi-shared descent](MULTI_SHARED.md) removes \(\min(\nu,J)\) at each step of this fixed-residue track. Our starting width will lie in \([a,3a]\), which is strictly below the target.

**Large \(\delta\).** If \(\delta\ge33\), take \(B=a\) or \(a+1\) of the right parity. Let \(S_B=2B+D\). We have \(P\ge 4S_B^2+2\delta S_B\). Indeed \(S_B\le4a-\delta-2\), and the difference
\[
 a\delta(2a-\delta-4)-4(4a-\delta-2)^2-2\delta(4a-\delta-2)
\]
is concave in \(\delta\) and positive at both endpoints \(33,a-3\), where it is \(2a^2-365a-2590\) and \(a^3-46a^2-5a+2\), respectively. At this start the critical budget minus \(r_0(B)\) is \(k=\lceil(P/S_B-J)/4\rceil\ge S_B-1\), since \(J\le2\delta+3\). The archived \(B\le3a\) theorem gives full critical span, with surplus at most \(S_B-1\). By integer concavity of generic ranks of *actual* sums (proved in [START_FROM_SMALL_WIDTH.md](START_FROM_SMALL_WIDTH.md)), removing \(k\) labels leaves independent \(r_0(B)\) old tangent spaces.

**Small \(\delta\).** If \(1\le\delta\le32\), use the reciprocal interval proof in [START_FROM_SMALL_WIDTH.md](START_FROM_SMALL_WIDTH.md). It works for this \(J\) as well: all derivative and interval-length bounds there are unchanged by translation in \(q\), and its candidate now has
\[
 q=(P/X-J)/4 > (1.9982a/7.5-67)/4>15\cdot67/4\ge15J/4 .
\]
So the chosen surplus is at most \(15(4q+J)/64\le q<S_B\), where \(B=(S_B-D)/2\) is of the desired parity and lies in \([a,3a]\). Thus \(r_0(B)+q\) really is the critical ceiling, and the same archived rank and integer concavity prove actual old tangent independence at \(r_0(B)\).

**Propagation at the exact rate.** The signed expected deficit of the fixed-residue budget is \(\Psi(B)=(P-J S(B))/4\); it drops by \(J\) at each \(+2\) step. It is nonnegative at the start because literal tangent independence there was proved. The true generic corank \(\nu(B)\) is always at least \(\max(0,\Psi(B))\), by row count. The independent start gives equality, and the actual multi-shared decrement proves equality at every successive step. At the target \(r_0(b)=R\), so \(\Psi(b)\le0\) and hence \(\nu(b)=0\). Finally use the bounded-grid argument in SHORT_THIRD_TAIL.md.

This leaves intermediate short-third widths below the quadratic bound (except previously proved regimes), and does not give long-third \(c>a+b-2\) exclusion. At these shorter widths the critical residue can exceed \(a-3\), so the presently proved decrement need not keep pace with the expected deficit.
