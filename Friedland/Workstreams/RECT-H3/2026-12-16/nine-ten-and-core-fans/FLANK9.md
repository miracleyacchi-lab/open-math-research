# Nine rows beyond the upper seam

**M.** Every strict H3 triple with $a=9,\ b\ge65$ has actual critical tangent rank $abc$ and a bounded integer-grid witness. This proof uses the geometric arguments of HIGHER §§1–3 in five-rows-and-third-width, not its restricted numerical conclusion as a substitute for the flank. All labels and dependencies refer to the frozen RECT-H3 papers and the two seam notes in this package.

Write $L=b+7,\ R=\lceil9bc/(L+c)\rceil,\ E=9b-R=\lfloor9bL/(L+c)\rfloor$. The short/diagonal results and THIRD handle $c\le L$ or $E\le3b$. For $L<c\le2L-6$ use NINE_TEN and NINE_TWENTYFOUR up through $t=c-L=3b/4$, with the archived three separate certificates where required, and seam910 and seam924 above that threshold. It remains to assume $E>3b,\ c\ge2L-5$. In particular $9bL/(L+c)>3b$ gives $c<2L$. Also
$$
 3b<E\le3b+\frac{15b}{3L-5}<3b+5,\qquad L\ge72.
$$

Apply HIGHER §3 at $k=5$ with reserve $t_{\rm res}=10$ (not the gap $c-L$), $B=b-5$ and $h=\lceil(E-10)/B\rceil=4$. Indeed $3B<E-10\le4B$. Then $0\le10\le a+k-2$, $p_0=\max(5,4+3,10-5+1)=7<9$, $(p_0-1)k=30\ge10$ and $T=\lfloor B/4\rfloor\ge15\ge k$. Thus $(a-p_0)T\ge30=(a-1)k-10$, proving record dominance by HIGHER (5). In particular no general-position hypothesis is being added. Here $D=c-L>0$, $E-L>10$ and $L<(E-L)^2-2(E-L)$; the hypotheses for the charged alternatives of HIGHER hold at either support.

Use $Q=E/L,\ u=Q-1,\ U=L/D$. Then
$$
 3-21/L<Q<3-16/L,\qquad 1<U\le L/(L-5),\qquad Q+U<4.
$$
For the last inequality $5/(L-5)<16/L$ suffices. In particular $u>1$ and $\lceil E/(b-1)\rceil\le4\le k+1$. If $m+j\le b-k$ then HIGHER (2) requires $5<Q+1+\max(U,1/u)=Q+1+U<5$, impossible.

If $m+j>b-k$, the sufficient derivative inequality HIGHER (3) holds, since
$$
 u/U-1>(2-21/72)(1-5/72)-1>33/72
 \ \ge\ \frac{a+k-3}{L}(u^2-1).
$$
But $Q\in(2,3)$, so $Q^2/(Q-1)<9/2$ by monotonicity. Meanwhile $k\eta=5(b-8)/(b-4)\ge285/61>9/2$. This contradicts the required $k\eta<Q^2/(Q-1)$.

The two contact alternatives exhaust the actual generic-defect family, independently of its support rank. The absence of positive corank gives full tangent span. A full minor is a nonzero polynomial with integer coefficients of total degree at most $2abc$ in the factor coordinates. Interpolation in each variable gives an integer specialization in $\{0,\ldots,2abc\}$ preserving that minor. The usual dimension lower bound $r(a+b+c-2)\ge abc$ for a dominant $r$-term rank-one parametrization gives generic rank exactly $R$.
