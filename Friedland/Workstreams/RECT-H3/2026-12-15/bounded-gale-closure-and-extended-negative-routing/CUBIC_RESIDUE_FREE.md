## A residue-free region of cubic width

With $s\ge150$ let $D=\lfloor s/50\rfloor$. In the whole strict negative region of these papers it is sufficient that
\[
 J\le ((D-1)q+1)(t-D)(t-D-1).
\]
Indeed the upper gate of the Euclidean theorem then holds for both $D$ and $D-1$. If $J-R\le(q+1)W$, use the small-bin theorem. Otherwise $J-R>12D$. If $G_D^*=J-R_D\ge12D$ use $D$. In the remaining case $DR\ge R_D>J-12D$, whence $R>J/D-12>12D$ by $J>s^2$, $D\le s/50$. Since $R+G_D^*<J$, we have $G_{D-1}^*=R+G_D^*>12D$, and use $D-1\ge2$. This proves the criterion for all residues, including $R=0$. In particular it covers every such negative format with $L\le s^3/100$, since $J<L$, $D\ge s/75$ and $(t-D)(t-D-1)\ge(0.98s)^2$.


# Improved residue-free cubic band for the true negative budget

With the notation of [variable deficits](VARIABLE_DEFICIT.md) and [its Euclidean extension](EUCLIDEAN_DEFICIT.md), let \(s\ge100,\ t=s+1,\ L=qJ+R,\ 0\le R<J,\ J=tL-E,\ W=s(s-1)\) in the strict negative region \(sL<E<f(t)\). Put
\[
 D=\lfloor s/50\rfloor,\qquad w_D=(t-D)(t-D-1).
\]
There is full H3 if
\[
                        J\le(Dq+1)w_D.                       \tag{A}
\]
In particular **every such negative format with \(s\ge100,\ L\le s^3/53\)** is proved, without any restriction on residues, parity, gcd, or the ceiling surplus. Here \(R\) is a Euclidean remainder, not the critical rank.

**Proof.** The small-bin theorem handles \(J-R\le(q+1)W\), so suppose this fails. Write \(R_j=jL\bmod J\), \(G_j^*=J-R_j\), \(Q_j=\lfloor jL/J\rfloor\). If \(G_D^*\ge12D\), then \(G_D^*\le J\le(Dq+1)w_D\le(Q_D+1)w_D\), so use the Euclidean theorem with \(d=D\).

Otherwise put \(g=G_D^*<12D\). Since \(DR\ge R_D=J-g>J-12D\), we have \(R>J/D-12>12D\) (use \(D\le s/50,\ J>s^2,\ s\ge100\)). Also \(R+g<J\) because \(J-R>(q+1)W>12D\). Therefore \(G_{D-1}^*=R+g\). The upper bound in (A) together with \(R<J-(q+1)W\) gives
\[
 G_{D-1}^* < (Dq+1)w_D-(q+1)W+12D
 \le ((D-1)q+1)w_D-W+12D
 < ((D-1)q+1)w_D .
\]
If \(D\ge3\), apply the Euclidean theorem at \(d=D-1\), since \(12(D-1)<R+g\) and \(w_{D-1}\ge w_D\). If \(D=2\), the inequality instead gives \(J-R=G_1^*<(q+1)w_D\le(q+1)W\), a contradiction to failure of the small-bin theorem. The latter case therefore needs no use of a Euclidean theorem at \(d=1\).

Finally \(w_D\ge(49s/50)^2\) and \(D+1>s/50\), so
\[
 (Dq+1)w_D\ge (D+1)w_D >(49/50)^2\,s^3/50>s^3/53 .
\]
Thus \(L\le s^3/53\) implies (A) since \(J<L\). All these are symbolic inequalities. The integer-grid witness is inherited from the proved global constructions, not inferred from sample testing. This proves the cubic band, **not** the general unrestricted negative-budget case.


## Further increase of the available block size

For \(s\ge160\) the variable and Euclidean proofs still hold with \(2\le d\le s/40\) rather than \(s/50\). This gives, in the same true negative region, every format with \(s\ge160,\ L\le s^3/43\) without extra arithmetic hypotheses.

Here are the changes and the bounds ensuring that the earlier proof still applies. Put \(w=(t-d)(t-d-1)\), so \(w\ge(39s/40)^2\), and let \(X_{\rm edge}\) denote the optional group's excess directed crosses, previously \(X\). We still have \(X_{\rm edge}\le2sd\le .05s^2<w\). The lower bounds on \(M\) and on the number of large targets depend on \(J\ge s(s+1)+1\) and \(12d\), and \(M>.49J/d\) still follows from \(u>(J-3)/2\), since \(.01J>d+1.5\). In the shortfall calculation \((w+1)/(3w-9d)<.35\), and the \(0.95(R_d+6d)\) lower bound on eligible-bin excess follows directly from \(Q_d\ge2\) and \((w-2)+R_d-3-2(R_d+1)/w\ge .95(R_d+6d)\). The latter inequality follows by a positive coefficient of \(R_d\) and the value at zero using \(w\ge(39s/40)^2,\ d\le s/40,\ s\ge160\). The smaller estimates needed for the non-Euclidean version follow too. For Hall, \(A_0/(qJ)\le(2d+1)/J+1/w<1/250\) with the new bounds; the two forbidden-degree bounds sum to at most \(11+4dq+24 A_0<qJ/2<c\).

The old-product count in the Euclidean proof remains valid with the following replacement for its final comparison:
\[
 r-N\le34qds+12Js/w
 \le\left({34\over40}+{12\over (39/40)^2s}\right)L
 \le L-4s .
\]
Indeed \(L\ge J>s^2\) and \(34/40+(12/(39/40)^2+4)/160<1\). In the original non-Euclidean count, \(q(21ds+4)+12dsR/w \le .53qJ+.32R\le L-4s\) by the same lower bounds. Thus the projected rectangular and exceptional radial rank tests are unchanged. The proper-span estimates \(N>ab/3-2b>dL+4\) and \(f(2t)-E>dL+4\) when \(2t\le a\) follow from \(a\ge2s+1\), \(L\le2b\), \(L\ge s(s+1)+1\), \(d\le s/40\), \(s\ge160\). The varying-ratio margin stays positive:
\[
 ab/3-(2d+3)b-8dab/J>0,
\]
since \(8d/J\le1/(5s)\) and \(2d+3\le s/20+3\). No allocation, lift, or actual-arm argument changes. These estimates therefore give the same theorem with the enlarged range of \(d\).

Now take \(D=\lfloor s/40\rfloor\) in the residue-free proof. Its elementary fallback argument uses only \(D\ge2,\ J/D-12>12D,\ (q+1)W>12D\) and \(w_D\le W\); all still hold. The upper gate is larger than \((39/40)^2s^3/40>s^3/43\). This establishes the stated additional region without assuming a favorable Euclidean remainder.
