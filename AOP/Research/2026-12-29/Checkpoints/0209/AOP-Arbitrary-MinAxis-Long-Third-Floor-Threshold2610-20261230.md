# All sorted strict long-third true floors for a≥2610

Mathematical synthesis and exact arithmetic refinement, independent audit requested. This is not Lean or a new ceiling proof. Use strict \(a\le b<c<(a-1)(b-1),a\ge2610\), \(L=a+b-2,\ c>L,\ r=\lfloor abc/(L+c)\rfloor\), \(E=ab-r,\ P=ab/(L+c),\ Q=E/L,\ x=E/b\). The rank claimed throughout is \(r(L+c)\).

## 1. Upper half below b=a², Q≥5/4
For \(c\ge2b\) set the true rounded canonical threshold
\[
 S=\min\{s\ge24:L\le(s-14)s(s-1)+2s+1\}.
\]
At \(P\ge S\) the canonical \(s\ge S\) and \(a\ge3s+1\) exactly as before, so the new true positive/negative s24/2610 result consumes both signs. Otherwise \(P<S\). If \(m=\lceil\sqrt[3]L\rceil\ge23\), then \((m-8)(m+6)(m+5)=m^3+3m^2-58m-240\ge m^3\); evaluating the bound at \(s=m+6\) thus suffices. If \(m\le22\), evaluating at 29 suffices. Hence
\[
 S\le\max(29,\lceil\sqrt[3]L\rceil+6)<1.001a^{2/3}+7
\]
for \(b<a^2\). Here \(Q<S+1/L\), \(x<(SL+1)/b<2S\). Consequently \(a>13S\) and \(a>12Q+100\) at \(a\ge2610\), since \(a^{1/3}>13.7\), \(13.013+91/a^{2/3}<13.7\) and \(12.012+196/a^{2/3}<13.7\).

Use the exact signed FOLDED test as in the a4000 note, \(h=\lceil x\rceil,\ k=\max(h+1,\lceil Q\rceil+8),\ n/b=k-1-x\le8,\ \eta=(k(h+1)+h)/b\). If \(S\ge25\), minimality of S gives \(b>L/2>[(S-15)(S-1)(S-2)+2S-1]/2>4.4S^2\); at \(S\ge40\) the same product gives \(b>11.5S^2\). Check the literal row inequality via \((a-k)(1-\eta)>h(n/b)\):
- At S24, when \(k=h+1\) the numerator is \(\le2449\), so the row expression at \(a,b\ge2610\) exceeds 48. Otherwise \(k\le33,\ h\le32\), numerator \(\le1121\), row expression \(>8h\).
- At \(25\le S\le39,\ k=h+1\), \(\eta<(4S^2+6S+1)/(4.4S^2)<.965\), hence row expression \(>(2610-79)(.035)>78\ge h\). Otherwise \(k\le S+9,\ h\le S+8\), \(\eta<.433\) from \(((S+9)^2+S+8)/(4.4S^2)\), row expression \(>8h\).
- At \(S\ge40\), use \(b>11.5S^2\), \(a>13S\). If \(k=h+1\), \(\eta<.362\), row expression \(>.638(11S-1)>2S\). Otherwise \(\eta<.134\), row expression \(>.866(12S-9)>8(S+8)\).
In all \(k=h+1\) cases only \(n/b<1\) was used. All exact physical size gates follow, including \(b>2k-2\).

For \(Q\ge20\), \(b>4Q^2\) by the S24 or S≥25 bounds, and \(a>12Q+100\). Thus the same audited high-Q scalar check of the a4000 note applies verbatim (\(U\le1/4,\ W_0/c<.047,\ C_b<Q+4<k\)). For \(5/4\le Q\le20\), \(a>40Q+80\), \(U\le1/18,\ k\le41\); now \(W_0/c\le15Q/(4b)<.029\), \(W_0/(c-W_0)\le5Q/b\), so inside scalar addition \(<.767\) and outside addition at most \(40/(2610-80)\) times an argument \(<27\), below .427. Combined with \(C_s-Q\le95/18\) (or the old \(C_1\) alternative), this gives \(C_b-Q<6.5<8\). The actual hypotheses \(E>L,\ E<ab/2,\ r>E,\ r-1\ge c,\ r-1\le(a-1)(b-1)\) hold by literal strict balance and \(a>12Q+100\) in the high branch, with stronger \(a/Q\) in the bounded branch. This is the genuine signed FOLDED criterion, not the older larger numerical cutoff.

## 2. High endpoint \(1<Q<5/4\)
If \(b\ge12a\) and \(Q\ge6/5\), use old aspect-free signed FOLDED II (\(Q-1\ge10/a\)). If \(b\ge12a\) and \(1<Q<6/5\), the true ordinary charged branch applies with \(x_d=(E-b)/b<.3,\ e=(a-2)/b\le1/12,\ u=Q-1,\ f=E-L\ge2\) (f1 separately solved), \(\alpha=1-L/c>.999\). This is the same TWO_FREE_OFFSETS ordinary realization as in the b16a amendment, with \(n=a-2,\ d=E-b,\ T=\min\{\lfloor(b-d)/d\rfloor,\lfloor(b-2d)/n\rfloor\}\ge2,\ k=nT\). Indeed \(b-k\ge2d\) and \(b-k\ge d+Tf\) exactly as its original proof; no seam claim is invoked. Its signed inequality at a defect is \(ku<\max(Qu+1/\alpha,Q^2)\). If \(x_d\le.1\), the old two-floor lower bound is
\[
 ku\ge\min\{(nf/d)(1-2x_d)/(1+e),\ f(1-2x_d-e)/(1+e)\}>1.32
\]
using \(nf/d>1.99\); the maximum on the right of the charged constraint is at most 1.21. If \(.1<x_d<.3\), both definitions of T give \(T\ge1/(2x_d)\), using \(11x_d-24x_d^2>.5\) for the second. Thus \(ku\ge n(f/d)/(2(1+e))>n/13>200\), since \(f/d=1-e/x_d>1/6\). All original physical assumptions remain since \(c/L\ge a/(1+x_d)-1\) and strict balance; \(\nu+\sigma\) and \(\nu+\sigma w/L\) retain the true positive left-nullity margins.

For \(b<10a\) use the earlier exact small-Q FOLDED choices (the \(a\ge1000\) numerical hypotheses): if \(b<4a\) remaining \(f<30\), otherwise \(f<4.5(11)=49.5\). For \(10a\le b<12a\) put \(k=\lfloor31a/100\rfloor,\ h\le2\). Then \(\eta\le.093+.2/a\) and \((a-k)(1-\eta)\ge.69a(.907-.2/a)>.62a\ge h(n/b)\). From \(x\le11/8\) we have \(U<2/a,\ W_0/(c-W_0)<2/a,\ c>W_0\). The outside factor is at most \(1+.31/(10-.62)<1.034\). For \(Q-1\ge(7/2)/a\), \(C_b\le1.034(2a/7+2.822+2.5/a)<.31a-1\le k\), with the same \(C_s=C_0\), so the exact gate holds. Otherwise \(f<3.5\cdot13=45.5\). All remaining \(1\le f\le49\) are already covered at the same actual \(r\) by the prior f1/f2/bounded normals, \(49^2+5=2406<2610\).

## 3. Larger aspects and early long-third
If \(a^2\le b\le a^3/68,\ 2b\le c\le4b-L\), \(s\ge\lfloor a/4\rfloor\) and
\[
 (s-14)W\ge(a/4-15)(a/4-1)(a/4-2)\ge a^3/64-18a^2/16>a^3/68+a\ge L.
\]
The strict margin is \(a(1/64-1/68)>18/16+1/a\) at \(a\ge2610\). Thus both signed canonical gates apply. At \(c\ge4b-L+1\), the rounded \(Q\le a/4\) margin \(aL/[4(4b+1)]>1\) and the original wide signed FOLDED/charged apply. For \(b>a^3/68\), \(b>10^5a\) at \(a\ge2610\) and the original outer-code stripe with the audited 450/10^5 arithmetic refinement covers \(2b\le c\le3b\); for \(c>3b\ge4b-L+1\) use the high end. All \(c\ge2b\) are now covered.

For \(L<c<2b\), t=1..6 is the separate actual interval V2 a2610 packet proof; t=7..9 is the existing independent PASS a400 result. For t≥10 and \(b\ge400a\) the earlier Hall-\(\sqrt{ab}\)/MIX union applies directly. At \(b<400a\) use Hall-\(\sqrt{ab}\) if \(t\le\sqrt{ab}\). Otherwise \(b\ge4000\) because for \(b<4000,\ a\ge2610\), \(t<b-a+2<1392<a\le\sqrt{ab}\). Also \(t>20\sqrt b\), \(a-3>48\sqrt a\ge(12/5)\sqrt b\) and \(2a-4>100\sqrt a\ge5\sqrt b\) at \(a\ge2610\), so \(t<L-5\sqrt b\). Hence the **first** precise existing BRAID V2 domain applies; no 4000 first-axis corollary is needed. This uses the exact original geometry unchanged.

This closes the strict long-third lower at minimum dimension 2610 if the new amendments pass review. The separately verified short lower, exact diagonal, and prior FIRST_1000 genuine ceiling then give all ranks in the strict ordered \(b<c\) range. This is a threshold theorem, not proof of unrestricted AOP or Lean.

Frozen new input hashes: canonical s24/a2610 6d356cf3c744715ee7142e9108e9f120d3be3f1086cbcca38e01602eb72143c8; exact t1..6 actual interval V2 a2610 eacac16aef82f8c7be372147a5c99f746aadcf07424b67f506e2215e28131fb8; 450/10^5 outer arithmetic 2996778597e3f5862e347392985626ee5692233457ec9dac95f431af7e611837. The actual prior ceiling reference is unchanged FIRST_1000 blob 4c2de22cbc89417b0e122a67a88cc9423d6f4f0d.
