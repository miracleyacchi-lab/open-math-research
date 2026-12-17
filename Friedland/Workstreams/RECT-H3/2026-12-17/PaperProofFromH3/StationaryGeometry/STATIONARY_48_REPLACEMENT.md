# FORTYEIGHT §2: corrected pure-second batch capacity

**M, scope.** Strict rectangular H3, \(48\le a\le b<c<(a-1)(b-1)\)
and \(c>L:=a+b-2\). This replaces the capacity paragraph of
**STATIONARY_FOURIER**, fixed d6821a71, lines 72–81, **for this range only**.
Use its coded-arm construction, lines 3–66, with its audited common-mark
interpretation in GEOMETRY.md. No Lean or full H3 claim.

Put
\[
r=\left\lceil\frac{abc}{L+c}\right\rceil,\qquad
E=ab-r=\left\lfloor\frac{abL}{L+c}\right\rfloor,\qquad
\sigma=rL-cE=r(L+c)-abc,\qquad q=\lfloor E/b\rfloor .
\]
We have \(0\le\sigma<L+c\), \(r>ab/2>E\) since \(c>L\), and
\(L+c<ab<2r\) since \(c<(a-1)(b-1)=ab-L-1\). Thus
\(E\ge L\ge b\) and \(1\le q<a/2\). The required bound is
\[
 q\le E/b\le aL/(L+c)
 \quad\Longrightarrow\quad L+c\le aL/q,\qquad
 c\le(a/q-1)L.                                            \tag{A}
\]
The frozen text used \(L+c\le ab/q\), which is false: \((a,b,c)=(48,48,95)\)
gives \(L=94,r=1159,E=1145,q=23\), with
\(189\cdot23=4347>2304\). This refutes that estimate, not stationary
exclusion or H3.

A batch of third width \(1\le e\le b\) has capacity
\(t_e=\lfloor eE/b\rfloor\). Its quotient on division by \(e\) is \(q\);
also \(t_e b\le eE\) and \(t_e\le E<r\). The coded-arm construction applies
to that batch if
\[
 a\ge2q+3,\quad\text{or}\quad e<b,\ qe\le b,\ a\ge q+3.     \tag{B}
\]
A smaller load discards selected arm conditions, not any of the radials.

**First case.** If \(a\ge2q+3\), write \(c=sb+e\) with \(0\le e<b\).
Use \(s\) width-\(b\) batches and one final width-\(e\) batch if \(e>0\).
The capacity sums to \(\lfloor cE/b\rfloor\ge r\), since
\[
  cE/b-r=((a-2)r-\sigma)/b>0.                              \tag{C}
\]
This covers \(e=0\) without a zero-width batch.

**Second case.** Otherwise \(q\ge2\) since \(a\ge48\), and
\(a\ge2q+1\ge q+3\). Set \(e_0=\lfloor b/q\rfloor\).
We have \(e_0\ge2\), \(e_0<b\), \(q e_0\le b\), and
\(e_0>2b/(3q)\), because \(b/q<e_0+1\le3e_0/2\).
Use \(k=\lceil c/e_0\rceil\) positive widths \(e_j\le e_0\),
summing to \(c\). Each satisfies the second case of (B).
From (A) and \(L/b<2\),
\[
  k-1<c/e_0<3(a-q)L/(2b)<3(a-q).
\]
The strict middle inequality uses \(e_0>2b/(3q)\) and \(c>0\);
the bound in (A) need not be strict. On the other hand
\[
   cE/b-r>((a-4)r)/b>a(a-4)/2\ge3(a-q).
\]
The first two strict signs use \(\sigma<2r\) and \(r>ab/2\);
the final comparison uses \(a\ge48\). Consequently
\[
  \sum_{j=1}^k t_{e_j}>cE/b-k>r-1.
\]
The first inequality follows separately from
\(\lfloor s\rfloor>s-1\) even when \(s\) is integral. The sum is an integer,
so is at least \(r\). This covers all batches in the stated range.

**O, scope.** The small-first-axis dependencies listed in GEOMETRY.md
are not licensed by this restricted replacement. An all-axis arithmetic
correction, or proof that its own hypotheses cover the intended
smaller branches, is separate.
