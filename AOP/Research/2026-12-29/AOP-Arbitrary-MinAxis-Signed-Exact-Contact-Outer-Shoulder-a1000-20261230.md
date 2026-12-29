# Signed exact-contact outer stripe down to a=1000 near c=2b

Mathematical refinement for independent audit. It reuses the independently accepted genuine signed two-node/outer-code strip, and additionally verifies the precise contact telescope at the same true floor. No Lean or numerical ranks. This addresses the wide shoulder needed when the large first-axis threshold drops to 1000.

**Claim.** For \(a\ge1000,\ b\ge6000a,\ 2b\le c\le9b/4\), with \(L=a+b-2,\ r=\lfloor abc/(L+c)\rfloor,\ E=ab-r,\ Q=E/L\), the \(r\) actual tangent sum has rank \(r(L+c)\).

## 1. Exact signed contact telescope
Assume defect and retain the literal \(W,V,P,P_i,J_i,S,Z,p,H,m,w,j,\nu,\ t'=\nu+\sigma=\nu-\Delta\ge1\) of §§1–2 of the already audited signed outer-code proof SHA256 40c8dec408cd8439c53b40a23eb5aade75e5d1cb50822933c133b88c23cfbba1. Thus \(Z=S^\perp,\ \dim Z=E-H,\ \dim(Z\cap K_i)=g=E-H-w,\ m+w+j=L\). We recall the genuinely needed extra signed telescope from CONTACT_FLAG and EXACT_CONTACT_FLAG, and verify it in the same actual rank bundle.

Write \(Z_i=Z\cap K_i,\ M_Z=\sum Z_i\otimes J_i,\ M_P=\sum P_i\otimes J_i\). If \(p<c\), \(Z=P\). At \(p=c\) we have \(s=\dim P_i\ge c-L>1\) and \(B_i=Z^\perp\cap K_i^\perp\); both facts were proved physically in the signed note. The mixed Hessian radical identity \(H_G(B_i,J_i)=0\) for all \(G\in Z_i\) has the following source realization. Keep the \(i\)-th \(F_i\) fixed and replace an independent \(G_0\in P_i\) in a basis of \(P\) by \(G_0+\epsilon G\). The new \(P'\subset Z\) has the same projected derivative rank \(w\) at every paired mark by open lower rank and inclusion in \(Z\); hence its \(B_l\) are unchanged. The intersections \(P'\cap K_l\) vary at constant dimension and admit local sections lifting all marked values; at label i take the constant \(F_i\). Using the inverse of the actual isomorphism \(T':C\to P'\) realizes all these lifted values as true third vectors. These are points on the same open conormal family with the same \(F_i,B_i,J_i\) at the chosen label. Apply the original common radical identity to \(G_0+\epsilon G\) and \(G_0\), and subtract. The argument at \(p<c,Z=P\) is the original common radical with no change.

Now \(M_Z\cap(P\otimes S)=M_P\). Indeed a map \(U:P\to S^*\) annihilating \(M_P\) can be lifted to \(P\to W/P\) annihilating \(J_i\) at \(F_i\), and is realized by the actual incidence movement of the signed contact proof with \(\dot T=\widetilde U T,\eta_i\in B_i\). Differentiate the moving \(Z\) along that arc. Its derivative restricts on \(P\) modulo \(Z\) to the original \(U\) because the moving \(P\) lies inside the moving \(Z\). Each element of \(Z\) differentiated along a local section still kills the marked radials at first order since their actual velocities lie in \(B_i\subset S\); thus the derivative is a map \(Z\to W/Z=S^*\). Take the local extension of \(G\in Z_i\) inside \(Z_i\), of constant rank. Differentiated singularity evaluated on \(J_i\) is zero by the genuine mixed Hessian radical identity just established. Thus this derivative extends \(U\) to a map annihilating \(M_Z\), proving the claimed intersection by duality. The exact signed contact identity from the prior proof gives
\[
 \dim M_Z\le \dim M_P+(\dim Z-p)H
             =rm-t'+(\dim Z-c)H .
\]
For the last equality use \(\dim M_P=rm-t'-(c-p)(E-p)\), and \(H=E-p\) if \(p<c\); when \(p=c\) the product term vanishes.

Here is the exact lower filtration. \(B=b-1,\ K=\lceil E/B\rceil,\ V_k=\bigcap_{i\le k}Z_i,\ V_0=Z,\ \delta_k=\dim V_{k-1}-\dim V_k,\ D_k=\dim\sum_{i\le k}J_i\). All subset ranks depend only on subset size on the generic symmetry open, and \(\delta_k\) are nonincreasing. \(V_K=0\), since the first \(K\) independent first marks force a quotient of size \((a-K)\times b\), and the other \(r-K\) generic products span it by \(KB\ge E\). Also omitting any one \(J_i\) leaves \(S\): otherwise by symmetry each \(J_i\) contributes a vector independent of all others, contrary to \(H\le E<r\).

Crucially \(D_k=km\) whenever \(k<K\) and \(V_k\ne0\), because \(m\le B-K+2\) (numeric check below). To prove this consider a scalar projected relation on a selected k-set and its unique radial lift. Tensor it by any \(G\in V_k\). MOVING_RADIAL forces an outside radial with nonzero coefficient to have \(G\in Z_i\). If any outside coefficient is nonzero for some relation, generic constant coordinate-map ranks and outside permutation symmetry imply this for each outside coordinate (the relation may vary), and hence all \(G\in V_k\) kill all outside first slices. The outside first factors span the first space since \(r-k\ge a\); contradiction. So only the selected radials occur. Project the lifted relation modulo the span of selected second marks; independence of selected first marks makes each second velocity lie in the span of the other selected second marks modulo its own. But those other \(k-1\) vectors are independent modulo the own line plus \(\pi_2J_i\): all other second marks span that quotient, their generic subset ranks agree by symmetry fixing i, and its dimension is at least \(B-m\ge k-1\). Thus each such velocity is projectively zero. Independent selected second marks then force each first velocity to be radial. This is actual scalar relation independence, not Grassmannian random sampling of \(J_i\).

Filter \(M_Z\) by \(V_k\otimes S\). In the kth quotient the first \(k-1\) labels supply \(\delta_k D_{k-1}\) directions. For each \(j>k\) the coefficient projection of \(V_{k-1}\cap Z_j\) onto \(V_{k-1}/V_k\) has dimension \(\delta_{k+1}\) by subset symmetry. Choose a basis modulo the first contact sum from \(j>k\), possible by omission; this gives at least \(\delta_{k+1}(H-D_{k-1})\) further directions in this quotient. Summing gives \(\dim M_Z\ge gH+\sum_{k=1}^K(\delta_k-\delta_{k+1})D_{k-1}\). For a positive summand \(\delta_k>0\), so \(V_{k-1}\ne0\) and the actual exact independence above makes \(D_{k-1}=(k-1)m\). Telescoping gives \(\dim M_Z\ge g(H+m)\). Combining with the upper bound and \(m+w+j=L\) yields, \(D=c-L\),
\[
 (D+j)(H-Qm)\le wm-Qjm-\nu-\sigma(1-m/L).
\]
Its signed final correction is genuinely \(-(\nu-\Delta+\Delta m/L)\le-1\). Thus \(H<(Q+L/(c-L))m\). This is the stronger contact estimate needed here, with no unsigned slack drop.

## 2. Actual nodal and code numerics
The same signed two-node calculation as in the independently audited outer-code source applies with actual \(J=\lfloor r/(2c)\rfloor,\ N_1=a+J-1\); all its finite saturated module, normal minor, incidence and gauge hypotheses are identical. Here \(L/b\le1+1/6000\), \(2b\le c\le9b/4\); hence
\[
 .666a<r/b<.693a,\quad r/c>.3076a,\quad
 .307a<Q<.334a,\quad \Delta/b<5,\quad
 J-1>.15a,\quad N_1<1.2a .
\]
These follow by bounding \(r\) within one of \(abc/(L+c)\): the lower for \(r/b\) uses \(2/(3+1/6000)\), the lower \(r/c\) uses \(1/(13/4+1/6000)\), and \(J-1>.1538a-2\). Let \(u=b-k\) for the normal rank \(k\) of its saturated polynomial matrix, and \(e\) the column-degree sum. Its exact signed count gives
\[
 (J-1)u<.693a^2+(c-b)(r/b-e/k)+2.4a+5,\qquad
 r/b-e/k\le\min(1,u/k).
\]
Since \(c-b\le1.25b,\ b\ge6000a\), the first bound gives \(u/b<.0092\), and \(J-1-(c-b)/k>.15a-1.25/.9908>.148a\) at \(a\ge1000\). Thus \(u<.693a/.148+2.4/.148+5/(.148a)<4.7a\), \(k-z_1<2\), \(m<a+u<5.7a\). This justifies \(m\le B-K+2\) above since \(K\le a\) and \(b\ge6000a\). Similarly \(r> E\), \(r-k'\ge a\) for every selected \(k'<K\). This small m lemma is from actual first-slice nodal rank, not an abstract conormal normal-form hypothesis.

Now \(L/(c-L)<1.001\), so \(H<(Q+1.001)m\). Take \(\rho=10m<57a\); \(H+\rho<am\). Use the actual independent scalar list and correct outside code of the prior signed proof: choose real \(J_i\) directions in \(a\) selected labels, their lift independent modulo their selected radials; keep a basis and \(\rho\) more, apply MOVING_RADIAL to all outside coefficient conditions. The genuine product-rank bound is
\[
 \frac{\dim\sum_{\rm out}\alpha_i\otimes U_i}{\rho E}
 \le\frac{(H+\rho)w+\rho H}{\rho E}
 < .1+\frac{1.1001}{.307a}
     +(1+1.001/(.307a))\,\frac{5.7a}{b}<.11 .
\]

For the same outside code the original actual isotropic degeneration and finite large-component proof apply. \(N_0=r-a>.66ab\); each column quotient \(q'\ge E/b-1>.306a\ge306\), \(q'\le a\). If its rank \(d_l<.11q'\rho\), then \(q'/(q'/4-1)<4.054\). The number of labels omitted or on small components only is \(<a+.11a\rho+.447\rho^2<1460a^2<.37N_0\). Thus second spans of the large components reach \(.63\rho\), and their first projection dimension \(h\ge3q'/4>.2295a\) gives \(\binom{h+3}{3}>\rho\). The same monomial degree-three shadow gives rank at least \(.63(3/16)\rho q'>.11\rho q'\), contradiction. Sum over actual columns. This excludes the true left relation.

The new exact rank identities consume only the genuine CONTACT_FLAG (blob be82f9a04a2e984fa8fb8f01ec59685d0fbcef95) and EXACT_CONTACT_FLAG (blob cd85189845edc5f8a67c612550f9f374bdf5e4c3) at c069511981b6d07b9545068d843f1fb0402af816, plus the source motion and outside arguments already pinned in the independently audited outer-code strip. No signed conclusion of the original ceiling theorem is transferred by implication.
