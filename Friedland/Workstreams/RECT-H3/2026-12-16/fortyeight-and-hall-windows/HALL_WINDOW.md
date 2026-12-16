# Cyclic Hall windows and a width-free first third

**M.** In strict H3 write
\[
 4\le a\le b<c<(a-1)(b-1),\quad L=a+b-2,\quad t=c-L,
 \quad R=\left\lceil\frac{abc}{L+c}\right\rceil,\quad
 E=ab-R,\quad \sigma=RL-cE .
\]
If \(a\ge25,\ b\ge4a,\ t\ge5\), then **either** of the conditions
\[
      3t\le b \qquad\text{or}\qquad
      t^2+(a+3)t\le 2(a-7)L                                      \tag{W}
\]
suffices for actual full tangent rank and the integer H3 conclusion. In particular the second test includes \(t^2\le ab\): with \(x=\sqrt{b/a}\), the difference between right and left after division by \(a^2\) is at least
\( .44 x^2-1.12 x+1.3248>0\).
The lower shifts \(1,\ldots,4\) are separate inputs, not needed below.

Dependencies: under 2026-12-16 at e4a9da0519249347ba7059daf27d2121e06b2634, use the cyclic discrepancy method of SEVEN_EIGHT §1 (with the binary primitive fixed by direct difference below) and SIX_GATES §§1–2 (the mixed construction and its integer-rank conclusion, not a numerical width threshold). For §1 use the companion split-ladder geometry, slot placement and anchored arbitrary-margin theorems, in particular the sharper arbitrary-margin and automatic packet-length statements §§3–4. We distinguish the raw discrepancy \(X_g\) below from the slack-adjusted one denoted \(X_g\) in SIX_GATES.

## 1. A sufficient cyclic Hall test

Use cyclic indices modulo \(a\), and put
\[
 M_i=\lfloor (i+1)R/a\rfloor-\lfloor iR/a\rfloor,\quad
 K_i=b-M_i,\quad d_i=M_i+M_{i+1}-b,\quad S_i=M_id_i,
\]
\[
 e_g=c-M_g-M_{g-1},\quad N_g=R-M_g-M_{g-1},\quad
 X_g=K_ge_g-N_g .
\]
Assume \(M_i,K_i,d_i,e_i\ge1\), and \(\min M_i\ge\max K_i\). Choose integers \(Z_g\ge\max(0,X_g)\) with \(\sum_gZ_g=\sum_i S_i\). In fact \(\sum_i S_i-\sum_g X_g=\sigma\) by expansion. Fix \(2\le h\le a-2\), \(2\le k\le a-h\), allow sender \(i\) to use \(i+k,\ldots,i+k+h-1\), and denote the \(h\) possible visiting senders at \(g\) by \(J_g\). Suppose:

1. For each \(i\),
\[
 M_i\ge(h-1)(d_i+2),\quad n_i^*=\left\lfloor\frac{M_i-h+1}{d_i+1}\right\rfloor,\quad
 \lceil M_i/n_i^*\rceil\le\min_g e_g .
\]
The last test is automatic for \(a\ge4h+12\) by the companion anchored theorem.
2. For every \(g\),
\[
 \sum_{i\in J_g}M_i+Z_g+(e_g-1)\max_{i\in J_g}d_i\le K_ge_g .         \tag{1}
\]
3. For every cyclic interval \([p,q]\) of length between \(1\) and \(a-h\),
\[
 \sum_{i=p}^q Z_{i+k}\le\sum_{i=p-h+1}^{q}S_i .                     \tag{2}
\]

Then H3 holds. To see integral transport, replace the recipients by \(Z_g\) copies, senders by \(S_i\) copies; Hall reduces to testing whole recipient sets. Index recipients by \(i=g-k\), so the sender neighborhood of \(i\) is \([i-h+1,i]\). If the union of neighborhoods is the whole cycle, use equality of totals. Otherwise cut at a missing sender, and consider each connected component of the union, thus an interval \([p-h+1,q]\) where \(p,q\) are the extreme recipient indices belonging to that component. Filling recipient holes only increases demand, so (2) suffices after summing over components.

Now split each sender's margins by the sharper arbitrary-margin theorem. Its lengths fit every receiver, its full-kernel dimension is \(d_i\), and its targets are exterior (distinct from the sender and successor). Each receiver can reserve the whole of every visiting group, hence at most \(\sum_{i\in J_g} M_i\) labels. Since \(\delta_g=Z_g-X_g\ge0\), (1) is exactly the sufficient slot-load bound with this conservative count. The unguarded construction applies by the balanced successor inequality \(M_{i+1}\ge K_g\); the split-ladder proof realizes these rows simultaneously in the true tangent degeneration. This is not an assertion based solely on the integer transportation.

For \(k=2\), let \(C_i-C_{i-1}=S_i-Z_{i+2}\) with integral \(C_i\). A sufficient test for (2) is
\[
 \operatorname{osc} C=\max C-\min C\le(h-1)\min_i S_i              \tag{3}
\]
by summing differences on each interval.

## 2. Counts and discrepancy

For the remainder take \(a\ge25,b\ge4a,t\ge5\), and set
\[
 \mu=R/a,\quad\kappa=b-\mu,\quad m=\lfloor\mu\rfloor,\quad
 D=2m-b,\quad \bar d=2\mu-b,\quad d_0'=bt/(2L+t),\quad
 \mu_0=(b+d_0')/2 .
\]
The prime on \(d_0'\) denotes the unrounded value, not the class at vertex zero. Then
\[
 d_0'\le\bar d<d_0'+2/a,\qquad d_0'-2<D<d_0'+2/a,\qquad
 d_i\in\{\lfloor\bar d\rfloor,\lceil\bar d\rceil\}
\]
by consecutive flooring. In particular \(r=\min_i d_i=\lfloor\bar d\rfloor\ge2\): indeed
\(d_0'\ge5b/(2a+2b+1)\ge 2-2/(10a+1)\).
The unrounded \(R\) is thus at least \(a(b+2)/2-a/(10a+1)\), whose ceiling is at least \(a(b+2)/2\) since the latter benchmark is integral or half-integral. It follows \(D\ge1,\ m\ge b/2\). Also \(2D\le t\) by integrality and \(D<t/2+2/a\).

Set \(s_g=\lfloor(g+1)\sigma/a\rfloor-\lfloor g\sigma/a\rfloor\), \(Z_g=X_g+s_g\), \(k=2\). For \(u_i=M_i-m,\ \omega_i=-\{(i+1)R/a\}\), the discrepancy method of SEVEN_EIGHT (1) gives, up to a common constant,
\[
 C_i=(m+D)\omega_i+(2m-D-1)\omega_{i+1}
 +(m+t-2D+a-3)\omega_{i+2}
 -u_{i+1}-u_{i+2}-u_{i+1} u_{i+2}+\{(i+3)\sigma/a\}.
\]
Here the indexing and sign of the binary primitive are fixed directly: its difference is \(u_i+u_iu_{i+1}-u_{i+2}-u_{i+1}u_{i+2}\), exactly the quadratic terms after using \(u_j^2=u_j\) in \(S_i-X_{i+2}\). The identity is dimension-free; the remaining terms follow by taking differences using \(\omega_i-\omega_{i-1}=u_i-\{\mu\}\) and the zero sum of increments. The three coefficients are nonnegative with sum \(2b+a+t-4\); the binary and final fractional terms contribute oscillation at most four. Thus
\[
               \operatorname{osc} C\le2b+a+t.                      \tag{4}
\]

## 3. Quadratic branch

Assume \(t^2+(a+3)t\le2(a-7)L\). Then \(t<.7 b\): at \(t=.7b\), after division by \(ab\) the left is at least \(.49 b/a+.7\), exceeding \(2+2a/b\) for \(b/a\ge4\). Thus \(K_i\ge2\) by \(\bar d<.35b+.08,\ b\ge100\). Also
\[
 0< e_g=a-2+t-d_{g-1}<.95b,\qquad
 s_g\le(2L+t)/a+1\le3.2b/a+1 .
\]
With \(v=d_{g-1}-\bar d,\ u=M_g-\mu\) one has
\[
 Z_g=\mu\bar d-(\kappa-1)v-e_g u+(s_g-\sigma/a)
       >\mu\bar d-\kappa-e_g,
\]
using \(|v|,|u|<1\). For \(r\ge3\), \(\mu\bar d-\kappa\ge b\). For \(r=2\), \(d_0'<3\) implies \(t<3(2a+2b-4)/(b-3)<8\); then \(e_g\le a+3<b/2\le\mu\bar d-\kappa\). Hence \(Z_g\ge0\) in all cases.

If \(2\le r\le5\), take \(h=4\). By (4), \(\operatorname{osc} C<3b\le3\min S_i\). Also \(\max d_i\le6,\ \min M_i\ge50\), so the group lengths are at most \(2\max d_i+2\le14\le\min e_g\) by the anchored margin theorem and \(e_g\ge a-2+5-6\). For (1) use
\[
 N_g-\sum_{i\in J_g}M_i-s_g
 \ge(a-6)m-s_g\ge(a-6)b/2-3.2b/a-1>6(.95b).
\]
Here and below the \(h\) candidate visitors are disjoint from the two excluded owners.

If \(r\ge6\), take \(h=2\). Now \(\min S_i\ge3b\), \(M_i=d_i+K_{i+1}\ge d_i+2\); lengths are automatic since \(a\ge20\). Put \(e_0'=a-2+t-d_0'\). Then \(e_g-1\le e_0'<.95b\) and \(d_i\le d_0'+1+2/a\). The crucial exact identity is
\[
 \frac{e_0'd_0'}{\mu_0}=\frac{t(2a-4+t)}{2L+t}\le a-7 ,
\]
where the last inequality is equivalent to this branch. To prove (1), it suffices that \((e_g-1)\max d_i\le (a-4)m-s_g\). As \(m\ge\mu_0-1\), the needed rounding allowance is covered by
\[
 (a-4)+s_g+(1+2/a)e_0'
 \le(.25+.128+.01+1.08\cdot.95)b<1.5b\le3\mu_0 .
\]
This completes the cyclic Hall tests for the quadratic branch.

## 4. First-third complement

Suppose \(3t\le b\) but the quadratic test fails. Then \(b>10a\): otherwise
\[
 \frac{t^2+(a+3)t}{ab}\le10/9+1.12/3<
 1.44(1+.92/10)\le\frac{2(a-7)L}{ab}.
\]
Consequently \(t>10a/3\) by \(t^2+(a+3)t>1.44aL>1.44\cdot10.92a^2\). In particular \(b>250,\ m\ge125\). Since \(2L+t\le38b/15\),
\[
 D>d_0'-2>(10a/3)/(38/15)-2>30,\qquad
 7D<7b^2/(7b+6(a-2))+14/a\le b-16.
\]
For the last step the gap is at least \(138\cdot250/(7\cdot250+138)-14/25>16\). Hence \(D+2\le m/4,\ K_g\ge3m/4+1\), and all pairwise intersection dimensions \(M_i+M_j-b\le m/4\). This gives the triple and double intersection requirements of SIX_GATES §2.1.

Use the integer shift \(y_i=C_i+\lambda\) for which the midpoint of the extreme \(y_i\)'s differs by at most one from \((r+1/2)m/2\). In the notation of SIX_GATES,
\[
 q_i=\lfloor y_i/d_i\rfloor,\quad r_i=y_i-q_id_i,\quad
 \epsilon_i=\mathbf1_{r_i>0},\quad p_i=M_i-q_i-\epsilon_i,\quad n_i=d_i+1 .
\]
By (4), \(\operatorname{osc} C\le(73/15)m\). For each regular size \(P=p_i,q_i\) this gives
\[
 |P-m/2|\le ((73/30+1/4)m+1)/31+1<.10m .
\]
Indeed the shift contributes at most one before division, \(d_i\) differs by at most \(1/2\) from \(r+1/2\), and for \(p_i\) the single extra owner unit minus the upward rounding is of absolute value at most one. Thus \(.4m\le P\le.6m\), \(P-d_i\ge.15m,\ n_i\le P\le K_g\). Also \(e_g-2-n_i\ge a-9+t-2D\ge16\).

At target \(g\) write \(i=g-2,j=g-3,\ K=K_g,\ e=e_g,\ P=p_i,\ Q=q_j,\ n=n_i,\ n'=n_j\), and
\[
 T=Pn+Qn',\quad s=\epsilon_i(n-r_i),\quad u=\epsilon_j(r_j+1),\quad H_0=T+s+u .
\]
Each of \(s,u\) is at most \(m/4\). The recurrence gives
\(H_0=Ke-N_g+s_g+P+Q+\epsilon_i+\epsilon_j\le Ke\)
since \(N_g\ge(a-2)m,\ s_g\le(2L+t)/a+1\le.203m+1\).

Here are lower bounds for the joint regular rank \(\operatorname{reg}(K',l)\) of SIX_GATES §2.2, allowing \(l=e,e-1,e-2\) and any projected dimension \(0\le K'\le K\).

* If \(P,Q\ge l\), then \(P-\lceil Pn/l\rceil\ge l-n\ge16\), and likewise for \(Q\). Private widths and fractional pooling therefore give \(\min(T,K'l)\).
* Otherwise \(l\ge.4m\). Give each short cluster (\(P<l\), or \(Q<l\)) its own private width \(n\) or \(n'\), and a long cluster its own \(\lceil Pn/l\rceil\) or \(\lceil Qn'/l\rceil\). This realizes all \(T\) regular dimensions by the elementary and CUBE tests of SIX_GATES §2.2. The combined width \(U\) is at most \(2.5(m/4+1)+1\) since at least one is short and \(P,Q\le.6m\). In particular \(K-U\ge.125m-2.5\ge.105m\). Deleting middle coordinates from this witness loses at most \(l\) dimensions per coordinate, and padding loses none. Thus the regular rank is at least
\[
                 T-l\max(U-K',0).
\]
This is a minor bound for the projected regular family; projection and coordinate deletion act on the ordinary cluster matrices, so a witness also gives a generic bound by openness.

In both cases \(\operatorname{reg}(K,l)\ge\min(T,Kl)\), giving the three whole-slot tests of SIX_GATES §2.3 by \(H_0\le Ke,\ K\ge\max(s,u)\). For a nonempty subset of \(\nu\) ordinary regular blocks write \(w\) for total size, \(v\) for total size minus marked dimensions. Then \(w\le.6m\nu,\ v\ge.15m\nu\). Assume \(v<K\), since otherwise completion is automatic. If both active clusters are long at \(l=e\), then
\[
 ve+\operatorname{reg}(K-v,e)\ge\min(Ke,T+ve)\ge\min(Ke,H_0+w)
\]
since \(e\ge16\). Otherwise \(\nu\le6\) by \(K\le m\), and
\[
 ve+\operatorname{reg}(K-v,e)\ge T+e\min(v,K-U)
      \ge T+.4m\cdot.105m\ge T+5.25m>H_0+w .
\]
The last inequality uses \(s+u\le.5m\) and \(w\le3.6m\). This proves every ordinary-subset test, hence the actual mixed tangent rank.

Both branches use the genuine simultaneous specialization and nonzero minor conclusion of their geometric inputs. In particular some \(abc\)-row square minor of the tangent matrix is a nonzero polynomial in the original factors, of total degree at most \(2abc\) since each column is bilinear. Integer grid interpolation on \(\{0,\ldots,2abc\}\) in each coordinate yields the H3 witness; the dimension lower bound gives the claimed generic rank. No threshold on \(b/a\) beyond \(b\ge4a\) occurs in (W).

Use [ANCHOR_SPLIT](ANCHOR_SPLIT.md) §§3–4 for the sharper margin theorem and automatic packet-length estimates, and the fixed SPLIT_LADDER.md geometry it cites. The corrected cyclic primitive appears in SEVEN_EIGHT.md §1 at `b505b83240697dd4a9fd9153709471ad18f56122`.
