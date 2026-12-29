# True long-third floor for all a≥30000: arithmetic closure of the upper-half aspect ranges

Status: separate mathematical audit requested. No Lean, numerical sweep, or new assumed generic geometry. This closes the upper half of the previous a≥100000 long-third assembly if reviewed; the final lower half also consumes the separately audited/queued short-gap 30000 packet amendment.

Use strict \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(r=\lfloor abc/(L+c)\rfloor\), \(E=ab-r\). Distinguish \(P=ab/(L+c)\), \(Q=E/L\), \(x=E/b\), and \(f=E-L\). Strict balance gives \(f\ge1\). The target rank here is \(r(L+c)\), not the prior ceiling.

## 1. The already audited signed canonical-positive V4 proof works at s≥60
Take exactly the rank geometry and allocation in AOP-Arbitrary-MinAxis-Signed-Wide-Canonical-Positive-General-V4-20261230.md (prior independent PASS), with its immutable WIDE_EVEN, WIDE_ODD and OVERLAP_BRIDGES/O1 sources. The rank inequalities in those original physical sources use \(s\ge4\) and the old first-axis restriction. The exact changed hypotheses here are \(s\ge60,\ a\ge3s+1\); retain the original canonical E-condition, \(c>L\) and \(E\le sL\). The stronger first-axis wording ensures \(L\ge6s\). In V4's notation \(m\) small, \(v=c-m\) large owners, \(G=sL-E\), \(W=s(s-1)\), all the quantitative uses of \(s\ge100\) are as follows:
1. \(m/c < 1/6+1/(6s(s-1))+1/(6(s-1))<1/5\) at \(s\ge60\). Thus \(v\ge4m,\ v\ge289\) (because \(c>L\ge360\)). This replaces its \(v\ge480\). Every stated bridge Hall test still holds: \(v\ge3\), the assigned weight \(d\) needs at most \((v+1)/2\) copies, and total requested units at most \(c/2+1\le v\). For remaining ordinary units \(v-c/2-1=(v-m)/2-1\ge m\) if \(m\ge2,v\ge4m\), and also if \(m\le1,v\ge289\). Likewise \(\lfloor v/2\rfloor-1\ge m\). These are the only use of the absolute \(v\) bound in the ordinary and H=2 pair-exchange unit counts. The isolated intermediate counts \(v-2\) and the cyclic shift by two are also sufficient since \(v\ge289\).
2. \(2/L+s/c<1/(3s)+1/6<.18\), ensuring \(m(s-1)<.18cG\) exactly as in V4. All reservations are still in the existing true local caps.
3. In its ordinary greedy subcase when 2 is absent, the displayed bound \(m<c[(s-2)+1/(s-1)]/L+1+1/(s-1)<c/6\) follows since
\[
 \frac{c}{6}-\frac{c[(s-2)+1/(s-1)]}{L}-1-\frac1{s-1}
 >1-\frac2{s-1}>0.
\]
Its free units and no-waste filling are unchanged. In the profile \(J=\{1,4\}\), \(G\le10\) and \(m/c<11/[6s(s-1)]+(1+1/(s-1))/(6s)<1/8\). The at least \(3m\) free units still pack the fours.
4. The old rank-one exterior exclusion is valid because \(r\ge\lfloor ab/2\rfloor\) and \(a,b\ge181\), so already \(r-s>L+1\) with \(b\ge a\ge3s+1\). The source fractional losses and actual curve/slot construction are unchanged. Neither a new owner nor an extra tangent direction is inserted by a probe.

The original sign identity, exact target shaving \(\Delta\), and auxiliary probes for incidence only therefore prove the signed positive at \(s\ge60\). At \(c\ge2b\), the old exact inequality \(E<f_{\rm can}(a/3)\), \(f_{\rm can}(j)=j(L-j+1)\), guarantees \(a\ge3s+1\). The already audited negative theorem applies at \(s\ge60\) and \(L\le(s-23)s(s-1)\). Thus both signs are covered if \(c\ge2b\) and
\[
       P\ge S=\max(60,\lceil\sqrt[3]L\rceil+23),
\]
because \(s>Q-1\ge P-1\), so \(s\ge S\).

## 2. Exact signed FOLDED arithmetic for the remaining upper-middle range
Assume \(a\ge30000,\ a\le b<a^2,\ c\ge2b,\ P<S\). Then \(L\ge59998>37^3\), so \(S=\lceil\sqrt[3]L\rceil+23\) and the potential \(S=100\) round-size obstruction disappears. Using \(Q<P+1/L\), \(L\le2b\), \(L<a^2+a\), and \(b^{1/3}>31\),
\[
 Q+1 < (2b)^{1/3}+26,\quad Q<1.001a^{2/3}+25,\quad
 b>7(Q+1)^2,\quad a>30Q+80.
\]
The actual rational checks are \(7(1.26+26/31)^2<31\) and \(30.03+830/a^{2/3}<31<a^{1/3}\). If \(Q\in[5/4,20]\), the old signed aspect-free FOLDED (I) applies directly since \(b\ge30000>64(21)^2\), \(a\ge30000>40\cdot20+80\). For \(Q\ge20\), use the exact same original signed FOLDED_CROSSES gate with \(k=\max(h+1,\lceil Q\rceil+8)\), \(h=\lceil x\rceil\), \(n/b=k-1-x\le8\), \(U=L/(c-L)\), \(W_0=a+k-3\).

The old general bounds \(k\le(7/3)(Q+1),\ h\le2(Q+1)\), \(k(h+1)+h\le5(Q+1)^2\) follow also here (only \(Q\ge20,\ x\le2Q\) were needed). To check the physical row gate, write \(\eta=[k(h+1)+h]/b\le5/7\).
- If \(b<10a\), then \(L<11a\) and \(Q<(11a)^{1/3}+25<4a^{1/3}\) for \(a\ge30000\). Thus \(a\ge100Q\) and \((a-k)(1-\eta)>8h\).
- If \(b\ge10a\), then \(x\le1.1Q,\ h\le1.1Q+1\), \(k\le\max(1.1Q+2,Q+9)\le1.45Q\). Consequently \(k(h+1)+h\le1.8Q^2\), \(\eta\le1.8/7\), and \((a-k)(1-\eta)>8h\) by \(a>30Q+80\).
Both imply \(b\ge k(h+1)\) and the exact integer gate \((a-k)\lfloor(b-k(h+1))/h\rfloor\ge n\). Also \(b>2k-2\).

Because \(c/L\ge a/x-1\ge a/(2Q)-1\), we have \(U\le1/13,\ c\ge aL/(3Q)\), \(W_0\le5a/4\), and \(W_0/c\le15Q/(4b)<.025\), using \(b>7(Q+1)^2,Q\ge20\). Thus \(W_0/(c-W_0)\le5Q/b\). In the original signed scalar formulas \(C_s=C_0=Q+Q(1+U)/(Q-1)\), so \(C_0-Q\le(20/19)(14/13)\). The inside added term is at most \(5/7\), so the entire inside argument is \(<Q+2\). Since \(2k/b<.032\), multiplying by \((b-k+1)/(b-2k+2)\) adds less than \((25/72)(22/21)<.365\): use \((k-1)/(b-2k+2)\le(25/24)(7/3)/(7(Q+1))\). Hence \(C_b<Q+3<k\). This satisfies all original exact physical rank gates. E>L,E<ab/2,r>E,r-1≥c and r-1≤(a-1)(b-1) hold here: \(Q<a/30\) gives \(E\le2Qb<ab/2\), and strict balance with \(c>L\) gives \(abc/(L+c)-c\ge2c/(L+c)>1\).

## 3. Exact high-end gate shrinks bounded residual normals
For \(1<Q<5/4,\ b\ge24a\), use prior signed charged/physical-f=1. It applies because \(x-1<.25+1.25/24<.303\). For \(b<24a\) check the small Q signed FOLDED gate as follows.

If \(a\le b<2a\), the original aspect-free II applies if \(Q-1\ge10/a\); otherwise \(f=(Q-1)L<30\). If \(2a\le b<4a\), take \(k=\lfloor a/5\rfloor\), \(h\le2\), \(n/b<k\). Then \(\eta\le .3+1/a\), so \((a-k)(1-\eta)\ge.8a(.7-1/a)>2k\) and the integer row gate holds. Also \(c/L\ge (8/15)a-1,\ U<2/a,\ W_0\le1.2a,\ W_0/(c-W_0)<3/a\), and the outside multiplier at most \(9/8\). If \(Q-1\ge6/a\), then \(C_s=C_0\) and the original \(C_b\) is at most \((9/8)(a/6+2.584+2.75/a)<a/5-1\le k\), already for \(a\ge1000\). Otherwise \(f<30\).

If \(4a\le b<24a\), take \(k=\lfloor a/4\rfloor\), \(h\le2\). Now \(\eta\le3/16+.5/a\), \((a-k)(1-\eta)\ge(3/4)a(13/16-.5/a)>2k\), \(c/L\ge(16/25)a-1,\ U<2/a,\ W_0\le1.25a,\ W_0/(c-W_0)<2/a\), and outside factor at most \(15/14\). With \(Q-1\ge(9/2)/a\), the same \(C_b\) is at most \((15/14)(2a/9+2.695+2.5/a)<a/4-1\le k\) for \(a\ge1000\). Otherwise \(f<(9/2)25=112.5\). All cases have \(c>W_0,b>2k-2,k\ge h+1\). The literal residual therefore has \(1\le f\le112\), with no implicit aspect defect. The independently accepted actual f1, f2 and \(a\ge f^2+5\) rank theorems cover it at \(a\ge30000\), with the exact same \(r\). This is not thinning from a ceiling.

## 4. Integration across all aspect regimes
For \(a^2\le b\le a^3/65\) and \(2b\le c\le4b-L\), \(P\ge a/4\) and \(s\ge\lfloor a/4\rfloor\). At \(a\ge30000\), \(\lfloor a/4\rfloor-23\ge .249a\) and thus
\[
 L\le a^3/65+a <(.249a)^3 \le(s-23)s(s-1).
\]
The strict middle inequality uses \(.249^3-1/65>10^{-5}\) and \(1/a^2<10^{-5}\). Hence the canonical signed positive and negative theorems both apply. For \(c\ge4b-L+1\), the exact continuous deficit lies \(\ge1\) below \(aL/4\), since \(aL/[4(4b+1)]>1\). Rounding still gives \(Q\le a/4\). The prior audited wide FOLDED law at \(Q\ge5/4\) and signed charged/f1 at \(1<Q<5/4\) apply for \(b\ge a^2\). If \(b>a^3/65\), then \(b>10^6a\) at \(a\ge30000\); for \(2b\le c\le3b\) use the independently PASS signed outer-code strip (original \(a\ge10000,b\ge10^6a\) statement suffices), and for \(c>3b\) we already have \(c\ge4b-L+1\) and use the same high end. Thus no old very-wide slab remains. §§1–3 handle \(b<a^2\), proving the true floor on all \(c\ge2b\).

For \(L<c<2b\) combine the separate checked t=1–6 threshold-30000 arithmetic amendment, the earlier t=7–9 exact physical overflow, and the accepted HALL/BRAID/early long union for \(t\ge10,a\ge4000\), as in the original a≥100000 assembly. This yields every \(L<c<(a-1)(b-1)\) at \(a\ge30000\), subject to the independent audit of the two new arithmetic amendments. Exact short strict c<L remains a separate proof, as do the prior genuine ceiling, largest-square c=b, and higher factors. No statement of full AOP is made.

Principal independent dependencies already on the research branch are AOP-Arbitrary-MinAxis-Signed-Wide-Canonical-Positive-General-V4-20261230.md, AOP-Arbitrary-MinAxis-Signed-Negative-Multicast-And-Tiny-20261230.md, AOP-Arbitrary-MinAxis-Signed-Folded-Crosses-20261230.md, AOP-Arbitrary-MinAxis-Signed-Folded-Aspect-Free-High-20261230.md, AOP-Arbitrary-MinAxis-Signed-Charged-High-Floor-b24a-20261230.md, AOP-Arbitrary-Aspect-Bounded-Normal-Fixed-Rank-Union-20261230.md and the independent-PASS very-wide outer-code proof SHA256 40c8dec408cd8439c53b40a23eb5aade75e5d1cb50822933c133b88c23cfbba1. The separate short-gap amendment SHA256 is 7903c0cab59ff8c12d36ddd31b5552847c62ba3f96d5306c7b43c4f28e877000. The exact source provenance for the ceiling remains distinct.
