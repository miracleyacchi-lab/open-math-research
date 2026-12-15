# Sharp prefix bound below the dense threshold

**Scope.** Paper argument for a subrange of RECT-H3, not a complete proof or a Lean result. It uses the [dense unequal transfer proof](https://github.com/miracleyacchi-lab/open-math-research/blob/3aa44b72edcc29a43c2a2d8b4f1658f537179418/Friedland/Workstreams/RECT-H3/2026-12-15/dense-unequal-no-parity/PROOF.md), henceforth D. Only the routing estimate changes.

## Theorem

Let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(r=\lceil abc/(L+c)\rceil=kc+y\), \(0<y<c\), \(d=ab-r-kL\), \(S=yL-cd\), \(J=k(k-1)\). Suppose
\[
 S=0,\quad k\ge7,\quad a\ge2k+3,\quad b\ge3k+3 .
\]
Write \(y/c=p/m\) in lowest terms and choose \(g=3\) or \(-3\) so that \(u=\{gp/m\}\le1/2\). It suffices that
\[
 J\ \ge\ \max\{L(1-1/m)-2k,\ L(1-u-1/m)\}. \tag{1}
\]
Then the full tangent span in RECT-H3 exists, with fixed integer factors in the required grid.

## Proof

Here \(d=Lp/m\) and \(F_{\rm high}=J+2k+d-L\ge0\) by the first term of (1). At positions \(i=1,\ldots,c\) put \(h_i=\lceil ip/m\rceil-\lceil(i-1)p/m\rceil\) and \(K_i=k+h_i\), extended periodically. The donor assigned to position \(i\) is \(i-g\bmod c\), supplying \(D_i=J+2k h_{i-g}\); the receiver there requires \(F_i=J+d-(L-2k)h_i\). With \(t=ip/m\), \(f=\{t\}\), summing gives
\[
 \Delta_i=\sum_{v=1}^i(D_v-F_v)
 = L(\lceil t\rceil-t)-2k\,\mathbf1_{0<f\le u}.
\]
Indeed, the sum of shifted bits is \(\lceil t-u\rceil\). If \(f=0\) the result is zero. For \(0<f\le u\) it lies between \(L/2-2k\ge0\) and \(L(1-1/m)-2k\). For \(f>u\) use \(f\ge u+1/m\). Thus \(0\le\Delta_i\le J\le D_i\), with both endpoint discrepancies zero. Send \(D_i-\Delta_i\) to \(i\) and \(\Delta_i\) to \(i+1\), omitting zero edges. The incoming loads are exactly \(F_i\).

The bipartite support is contained in a path, and the directed owner offsets are \(\{3,4\}\) or \(\{-3,-2\}\), with no loops, reversed pairs or transitive triangles since \(c\ge3k+4\). The subsequent sections of D, starting at “Transfer and leading assignments”, apply without using its density inequality: each donor and receiver has degree at most two, distinct split donors have distinct left receivers, the disjoint palette case holds since \(b-(k+1)\ge2(k+1)\), and \(a-(k+1)\ge k+2\), \(k\ge7\), \(c\ge3k+1\). These are the size bounds used in the tie specializations, isolated-edge count and coloring there.

Specifically, D produces full rank in the base cokernel by the differences of actual tangent columns at two marks with the same unperturbed third factor. Replacing these third factors \(e_i\) by \(e_i+\epsilon\sum_j d_{ji,t}e_j\) gives rank \(abc\) over the complex numbers by a nonzero leading minor. Each entry of the full tangent matrix is a product of at most two factor coordinates. The resulting nonzero \(abc\)-minor has degree at most \(2abc\), so grid interpolation gives one fixed choice of all factors in \(\{0,\ldots,2abc\}\) spanning the entire space. This proves the theorem.

## Perfect formats with no one-sided independent split

For **every integer** \(z\ge40\), take
\[
 a=8(z+1),\quad b=(z-2)(z+3),\quad c=z(7z-25).
\]
These are strict RECT-H3 formats: \(a\le b<c\), and for instance \(a-1>8z,\ b-1>z^2,\ c<7z^2\). Then
\[
\begin{aligned}
 L&=z(z+9),\quad L+c=8z(z-2),\quad r=(z+1)(z+3)(7z-25),\\
 S&=0,\quad k=z+4,\quad y/c=3/z,\quad d=3z+27,\quad J=L-2z+12 .
\end{aligned}
\]
All size hypotheses hold. Take \(g=3\); then \(u=9/z\le1/2\) and \(1/m\ge1/z\), irrespective of cancellation. The two terms of (1) are at most \(L-3z-17\) and \(L-10(z+9)\), both smaller than \(J\). This proves RECT-H3 on the entire family while \(J<L\).

For the infinite subfamily of even \(z\equiv1\pmod3\), \(z\not\equiv2\pmod{11}\), the three ratios \(r/a,r/b,r/c\) have respective reduced denominators \(8,z-2,z\). Indeed the first numerator is odd, the second is congruent to \(-33\pmod{z-2}\), and the third is congruent to \(3\pmod z\). Their corresponding numerators
\[
 (z+3)(7z-25),\quad (z+1)(7z-25),\quad (z+1)(z+3)
\]
exceed respectively \(c,c,b\). If an axis of size \(A\) is split into disjoint blocks of widths \(w_i\) with \(M_i\) marks supported on each, the dimension bound at a receiver of width \(w_i\) is
\(r w_i+M_i(B+C-2)\ge w_iBC\), with \(B,C\) the other two dimensions. In a perfect format, summing forces equality everywhere. Hence \(M_i/w_i=r/A\) and any positive block needs at least the reduced numerator in marks. This rules out a disjoint construction requiring independence of all owned marks along even one of the transverse factors, on **each** possible axis. It does not rule out other constructions. The proof above uses coupled, perturbed slices.
