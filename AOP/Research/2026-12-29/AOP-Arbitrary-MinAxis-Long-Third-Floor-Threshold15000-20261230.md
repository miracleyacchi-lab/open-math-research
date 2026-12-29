# All strict long-third true floors for a≥15000: final size-only refinement

Mathematical audit requested. This is a further exact-threshold amendment to AOP-Arbitrary-MinAxis-Long-Third-Floor-Threshold30000-20261230.md (SHA256 ed2c427ee92e6907075e008f2241d1ea2ae7418b26054c62cf1820e948af3181). It uses the same signed conditional-on-actual-geometry FOLDED inequalities and the canonical s≥60 tightening separately reviewed there. No numerical sweep, Lean or new ceiling claim.

Let \(a\ge15000,\ a\le b<c<(a-1)(b-1)\), \(L=a+b-2,\ c>L,\ r=\lfloor abc/(L+c)\rfloor\), \(E=ab-r\), \(P=ab/(L+c)\), \(Q=E/L\) and \(x=E/b\). The claimed rank is \(r(L+c)\) in the full indicated domain. Only the method thresholds are changed.

## 1. The upper half at b<a²
Assume \(c\ge2b,\ b<a^2\). As in the threshold30000 note, \(P\ge S=\max(60,\lceil\sqrt[3]L\rceil+23)\) is covered by actual canonical positive at \(s\ge60\) and the signed negative theorem. Consider \(P<S\). The \(1<Q<5/4\) analysis of its §3 is unchanged, since either signed charged/f1 or the signed FOLDED test plus \(f=E-L\le112\) suffices, and \(a\ge15000>112^2+5\).

Use the exact signed FOLDED test at \(Q\ge5/4\), with \(h=\lceil x\rceil\), \(k=\max(h+1,\lceil Q\rceil+8)\), \(n/b=k-1-x\), \(W_0=a+k-3\), \(U=L/(c-L)\) and \(\eta=(k(h+1)+h)/b\). The integer row gate follows from \((a-k)(1-\eta)>h(n/b)\). The two exact original scalar tests are \(k>C_s,C_b\) as quoted in the threshold30000 source.

### Bounded Q branch: Q≤20 or S=60
When \(S=60\), \(Q<60+1/L<61\) and
\[
 x < (60L+1)/b\le 120-119/b<120.
\]
When \(Q\le20\), \(x\le2Q\le40\). Thus in both branches \(h\le120,\ k\le121\), \(Q<61\). If \(k=h+1\), then \(n/b=h-x<1\), 
\[
 (a-k)(1-\eta)\ge(15000-121)(1-14761/15000)>120\ge h.
\]
If \(k=\lceil Q\rceil+8\), then \(k\le69,\ h\le68\), \(\eta\le4829/15000\) and \(n/b\le8\); the same row inequality is immediate from \(a\ge15000\). Also \(b>2k-2\).

Here \(a>40Q+80\), so \(U\le1/18,\ c\ge aL/(3Q), W_0\le5a/4\). Hence \(W_0/c\le15Q/(4b)<.016\) and \(W_0/(c-W_0)\le5Q/b\). Thus \(C_s-Q\le95/18\) (including the original \(C_1\) alternative near \(Q=2\)). The inside added term \((Q-1)W_0/(c-W_0)<5\cdot61^2/15000<1.241\). The outside multiplier adds at most \(120/(15000-240)\) times its inside argument, which is \(<68\). Hence \(C_b-Q<7.1<8\), and \(k\ge Q+8\) suffices.

### Unbounded Q branch: Q≥20, S>60, P<S
Since \(S>60\) implies \(\sqrt[3]L>37\), \(b>\tfrac12 37^3\) so \(b^{1/3}>29\). As in the earlier threshold derivation,
\[
 Q+1<(2b)^{1/3}+26,\quad Q<1.001a^{2/3}+25,\quad
 b>6(Q+1)^2,\quad a>22Q+100 .
\]
Use the exact margins \(6(1.26+26/29)^2<29\) and \(22.022+650/a^{2/3}<24<a^{1/3}\). The latter uses \(a\ge15000>24^3\). In general \(k\le(7/3)(Q+1),h\le2(Q+1),n/b\le8,\ k(h+1)+h\le5(Q+1)^2\). If \(b<10a\), \(Q<(11a)^{1/3}+25<4a^{1/3}\) at \(a^{1/3}>24\), so \(a>140Q\); \((a-k)(1-\eta)\ge(a-k)/6>8h\). If \(b\ge10a\), then \(h\le1.1Q+1,\ k\le1.45Q,\ \eta<1.8/6=.3\), as in the threshold30000 proof. Thus \((a-k)(1-\eta)>.7(a-k)>8h\) by \(a>22Q+100\). Both preserve the actual integer row conditions. Again \(b>2k-2\).

Now \(U\le1/9,\ c\ge aL/(3Q), W_0\le5a/4\), and \(W_0/c\le15Q/(4b)<.029\), giving \(W_0/(c-W_0)\le5Q/b\). Thus \(C_s=C_0\), \(C_0-Q\le200/171\), and inside scalar increment at most \(5/6\), so the inside argument is \(<Q+2.01\). Since \(2k/b<.038\), the multiplier correction is \(<(25/24)(7/18)(22.01/21)<.426\). It follows \(C_b<Q+3<k\). As in the earlier proof all genuine physical hypotheses hold: \(E>L,\ E<ab/2,\ r>E,\ r-1\ge c,\ r-1\le(a-1)(b-1)\), in particular from \(a>22Q+100\) in this unbounded-Q branch. The bounded-Q branch is much stronger on \(a/Q\). This closes all \(b<a^2\) for \(c\ge2b\).

## 2. The other aspect ranges and the first positive gaps
If \(a^2\le b\le a^3/65\), \(2b\le c\le4b-L\), then \(s\ge\lfloor a/4\rfloor\), and direct product comparison replaces the .249a estimate:
\[
 (s-23)s(s-1)\ \ge\ (a/4-24)(a/4-1)(a/4-2)
 \ \ge\ a^3/64-27a^2/16 \ >\ a^3/65+a \ \ge\ L .
\]
The second inequality is the product inequality for three numbers \(1-u\) with \(0\le u\le1\); the strict margin is \(a/4160>27/16+1/a\) at \(a\ge15000\). Thus both signed canonical gates continue to apply, with \(s\ge60\). For \(c\ge4b-L+1\), rounded \(Q\le a/4\) by the old strict one-unit margin \(aL/[4(4b+1)]>1\), so use the audited broad signed FOLDED/high-charged union at \(b\ge a^2\). If \(b>a^3/65\), then \(b>10^6a\) at \(a\ge15000\); the independently audited signed outer-code strip at \(2b\le c\le3b\) directly applies, and \(c>3b\) is again covered by the same wide signed FOLDED/high-charged union. Nothing from the old wide shoulder needs to be reapplied.

For \(L<c<2b\), use the earlier t=7–9 bounds and t≥10 interval union, and the separate branchwise 12000 t=1–6 physical packet amendment (SHA256 361d2ca24829eab9b315e50926aadc12bf518ec45ef133b848a7a4dcaf67f34a), if independently accepted. Thus the conclusions cover every \(L<c<(a-1)(b-1)\) at \(a\ge15000\). To obtain all genuine ranks for strict sorted b<c at this threshold one may pair with the already accepted strict short-side floors and diagonal, and the pinned prior genuine ceiling for a≥10000. The old ceiling remains a separate mathematical input, as do the independent actual unbalanced/endpoint law and the unresolved smaller first dimensions.
