# All early long-third true floors at a≥1000, t≥10 and c<2b

Mathematical signed BRAID arithmetic strengthening; no new geometry, Lean, or finite-rank sweep. Let \(a\ge1000,a\le b<c,\ L=a+b-2,\ 10\le t=c-L,\ c<2b\), with \(r=\lfloor abc/(L+c)\rfloor\). The genuine tangent rank is \(r(L+c)\).

For \(t\le\sqrt{ab}\) use the independently accepted signed Hall-\(\sqrt{ab}\) theorem (as early as a=88). For \(b\ge400a\) its union with the audited wide signed MIX/REP covers all \(t\ge10,c<2b\). Thus assume \(b\le400a,\ t>\sqrt{ab}\). Reuse the actual normalized satellite formulas (1)–(3) of AOP-Arbitrary-MinAxis-Signed-Braid-Bounded-Aspect-V2-20261230.md, after their signed physical source adaptation. In particular \(M_i,K_g,d_i,D,d,m,K_\pm,M_+,w\) have exactly the same definitions and \(D-d\le1\). Since \(c<2b\), \(t=c-L<b-a+2\), so \(t\le b\). Also \(L\le2b\), hence
\[
 D^*=\frac{bt}{2L+t}\ge t/5,\qquad
 d>D^*-2>\sqrt{ab}/5-2\ge6.26\sqrt b .
\]
The last follows from \(\sqrt a,\sqrt b\ge\sqrt{1000}\): \(\sqrt{1000}/5-2/\sqrt{1000}>6.26\). Also \(D^*\le b/3,\ D\le b/3+2,\ K_-\ge b/3-1,\ M_+\le2b/3+1,\ K_+\le b/2\). The unchanged one-packet choice \(w=W=\lceil\sqrt{D+1}\rceil+1\) has \(w\le.65\sqrt b\), using \(\sqrt{b/3+3}+2\le.65\sqrt b\) at \(b\ge1000\), so \(w\le d+1\).

Crucially use the strict \(c<2b\) in the **actual slot room** rather than the old \(t\le L-5\sqrt b\) gate:
\[
 K_--D-1\ge \frac{b(L-t)}{2L+t}-4
 \ge\frac{2a-4}{4}-4=a/2-5 .
\]
Here \(L-t>2a-4\), \(2L+t\le4b\). This exceeds .65√b: for \(b\ge4000\) use \(a/\sqrt b\ge\sqrt{a/400}\ge\sqrt{1000/400}\), while for \(b<4000\) the left is at least 495 and the right below 42. Thus the original literal \(w\le K_--D-1\) and \(d_i+1\le K_-\) are respected. Also \(\ell_g>0\) as in prior BRAID since \(d_{g-1}\le D^*+2<t/2+2\) and \(a\ge1000\).

The same symmetric prefix oscillation bound \(\le5b\) and the same \(y_i,q_i\) give
\[
 T=W+\lfloor(W+5b)/d\rfloor
 \le .65\sqrt b+(.65+5\sqrt b)/6.26<1.46\sqrt b .
\]
Also \(V\le3\) since \((M_++T)/K_-<3\), directly from \(b\ge1000\) and the uniform bounds above. In exact BRAID test (3), its first inequality follows from \(m-K_+=d_0\ge d-1>T+5\). For the second, its right side is at most \((b/2)(T+6)\). If \(b\ge4000\), 
\[
 (a-3)/\sqrt b\ge .997\sqrt{a/400}>1.576,\qquad
 (T+6)/\sqrt b<1.46+6/\sqrt{4000}<1.555 .
\]
If \(b<4000\), \(a-3\ge997>T+6\) directly. Thus \((a-3)m\ge(b/2)(T+6)\) in either. The exact true BRAID cap condition, parity and restored radial/normalized row counts follow using the earlier signed proof (σ nonpositive, no unproved lost ordinary direction). This proves the extension across the entire missing bounded-aspect band while preserving those original literal assignments.

The exact frozen old BRAID is blob ed1bce5f5f0b099f5a553ca93d3fc7b2a593c4fb at bc1d81d8fc7d682cf829aa767a37f898dbeffad2. The earlier signed Hall-\(\sqrt{ab}\) and signed MIX/REP inputs remain separate. There is no t<10 assertion here.
