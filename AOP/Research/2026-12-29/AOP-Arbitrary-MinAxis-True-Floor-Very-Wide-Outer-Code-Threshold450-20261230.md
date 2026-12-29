# Arithmetic strengthening of the signed two-node outer-code strip

Mathematical corollary of the actual geometric proof in AOP-Arbitrary-MinAxis-True-Floor-Very-Wide-Outer-Code-20261230.md, SHA256 40c8dec408cd8439c53b40a23eb5aade75e5d1cb50822933c133b88c23cfbba1. This note strengthens both size thresholds and separately awaits its arithmetic audit. No new Lean check or slope/format extrapolation.

**Claim.** For all integers \(a\ge450,\ b\ge10^5a,\ 7b/4\le c\le3b\), the \(r=\lfloor abc/(a+b+c-2)\rfloor\)-tangent sum is generically independent.

Use the same actual \(L,N,E,r,\Delta,\sigma,Q\), genuine defect incidence and physical spaces \(H,m,w\). The geometric upper (1) of the original note is valid unchanged, since \(\nu-\Delta\ge1\), and the strict width guarantees \(c>L\), \(r-1\le(a-1)(b-1)\), and a full third-support \(p=c\) still has \(s\ge c-L>1\). In the nodal test all polynomial and radial conditions use this actual \(r\). In particular \(1\le L/b\le1+10^{-5}\) gives
\[
 .63a<r/b\le.75a,\qquad r/c>.2499a,\qquad
 \Delta/b<5,\qquad .249a<Q<.364a .
\]
For the only changes to the original inequalities, use \(r/b>(7a)/(11+4\cdot10^{-5})-1/b\), \(r/c>a/(4+10^{-5})-1/c\), and \(Q\ge a/[4(1+10^{-5})]\). With \(J=\lfloor r/(2c)\rfloor\) we still have \(J-1>.12495a-2>a/9,\ N_1=a+J-1<1.2a,\ 2J\le N_1+1\). Thus the exact saturated-product incidence and gauge argument gives
\[
 (J-1)u<.75a^2+(c-b)(r/b-e/k)+2.4a+5,\qquad
 r/b-e/k\le\min(1,u/k),
\]
with \(u=b-k\). First \(u/b<6.75\cdot10^{-5}+18/a+21.6/b+45/(ab)<.0401\). Consequently \(k>.9599b\) and \(J-1-(c-b)/k>a/9-2/.9599>a/10\) since \(a/90\ge5\). It follows \(u<7.5a+24+50/a<7.555a\), \(k-z_1<2\), \(m<a+u<9a\).

The bound \(L/b\le1+10^{-5}\) gives \(c/(c-L)\le 7/(3-4\cdot10^{-5})<2.334\), hence \(H<2.334 Qm\) as before. This time take \(\rho=22m<198a\), so \(H+\rho<am\) by \(a\ge450,\ Q<.364a\), and every actual selected \(J_i\) quota is at most \(m<b-a\). The physical same-label selection and moving-radial argument is unchanged:
\[
 \frac{\dim\sum_{\rm outside}\alpha_i\otimes U_i}{\rho E}
 < \frac{2.334}{22}+\frac{1}{.249\cdot450}+\frac{2.334\cdot9}{10^5}<.12.
\]
We still have \(N_0=r-a>.62ab\). In the isotropic column degeneration, \(q'\ge a/4-1>.24a\ge108\), \(q'\le a\). If a tested product rank \(d_l<.12q'\rho\), then \(q'/(q'/4-1)<4.154\) gives at most
\[
 a+d_l+\frac{d_l\rho}{q'/4-1}
 < a+.12a\rho+.499\rho^2<19587a^2<.32N_0
\]
exceptional labels. Thus large components' code spans cover at least \(.68\rho\). Each large component has first projection dimension \(h\ge3q'/4\ge 3a/16-3/4>.185a\). The original degree-three lex argument applies since \(\binom{h+3}{3}>.185^3 a^3/6>213a>198a\). The product rank lower bound is \(.68\rho(3q'/16)=.1275\rho q'>.12\rho q'\), contradiction. Summing columns contradicts the actual outside upper bound.

The strengthening needs no additional abstract moving-plane or normal-sampling assumption. It does not cover smaller aspect ratios, the short positive gaps, ranks outside this strip, or all smaller \(a\). 
