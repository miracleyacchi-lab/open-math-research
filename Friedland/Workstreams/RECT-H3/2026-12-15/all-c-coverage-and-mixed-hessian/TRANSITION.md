# Short third axis, and localization of the transition gap

## 1. A quadratic aspect range for c<L

In strict H3, **every** \(c<L\) satisfies H3 for \(a\ge110,\ b\le a^2/4-6a\). It is enough to find an integer \(h\ge21\) with \(f(h)\le ab/2\) and \(L\le h^2-5h+1\): indeed \(E\ge\lfloor ab/2\rfloor\), and the proof by G23 in ALL_C applies.

* For \(b\le4a\), take \(h=\lfloor7a/24\rfloor\). The inequality \(f(7a/24)\le ab/2\) follows first at \(b=a\) from \((7/24)(2-7/24)<1/2\), then for greater \(b\) from the two slopes. Also \(h^2-5h+1\ge49a^2/576-49a/24+7\ge5a-2\ge L\).
* For \(4a<b<a^2/8\), take \(h=\lfloor2a/5\rfloor\). Then \((a/2-h)b\ge .1ab>.4a^2\ge h(a-1-h)\). Moreover \(h^2-5h+1\ge .16a^2-2.8a+7\ge a^2/8+a-2>L\).
* For \(b\ge a^2/8\), take \(h=\lfloor a/2\rfloor-2\). Now \((a/2-h)b\ge 2b\ge a^2/4\ge h(a-1-h)\). And \(h^2-5h+1\ge a^2/4-5a+79/4 > L\).

The polynomial comparisons at \(a=110\) in the first two cases are strict, and the differences are increasing thereafter. All three choices have \(h\le a-1\).

## 2. A six-s transition at canonical size \(s\)

Let \(s\) be the greatest integer at most \(a-1\) with \(f(s)\le E\), assuming such an index exists, and put \(B_s=(\lfloor s/2\rfloor-3)s(s-1)\). For arbitrary \(c\) in strict H3, if
\[
 s\ge60,\quad L\le B_s,
\]
then H3 follows **unless** \(E\) lies in the explicit integer window
\[
 sL-6s+1\le E\le sL.
\]
Indeed equality layers are already covered; in a strict adjacent layer the whole branch \(E\le sL-6s\) follows from G23, since \(E-f(s)\le s(s-7)\). If \(E>sL\), the MULTICAST and SMALL_Y theorems cover every strict negative residual under \(L\le B_s\). This leaves a window of at most \(6s\) values of \(E\), not \(6s\) necessarily difficult formats or counterexamples.

In particular, in the **explicit cubic band** let \(s_0=\lfloor(a-1)/2\rfloor\). If
\[
 c<L,\quad a\ge121,\quad (a-2s_0)b\ge 2s_0(a-2)+2,\quad L\le B_{s_0},
\]
then H3 holds. The first displayed inequality involving \(b\) ensures \(E\ge\lfloor ab/2\rfloor\ge s_0 L+1\). To identify the canonical size, write \(D=L-c\in[1,a-3]\). Then
\[
 E\le \frac{ab}{2}+\frac{abD}{2(2L-D)}
 <\frac{ab}{2}+\frac{a(a-3)}4
 < f(a/2),
\]
where \(2L-D>2b\), and \(f(a/2)=ab/2+a(a-2)/4\). Since \(s_0+1\ge a/2\) and \(f\) is increasing in this range, \(E<f(s_0+1)\); also \(E>s_0L\ge f(s_0)\). Apply the negative side just proved. In particular, these conditions permit \(b\) of order \(a^3\), not only a bounded aspect ratio. The proof does not claim to cover the transition window or the cubic-exterior regime in general.
