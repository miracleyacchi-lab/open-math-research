# Crossing coefficient one in the second negative layer

**M.** In strict rectangular H3 suppose
$$
 a\ge10^{10},\qquad 2\le Q=E/L\le 59/20,\qquad
 \frac{a^2}{120Q}\le b\le\frac{23 a^2}{20Q}.
$$
Then the original critical tangent map is surjective and gives the exact integer-grid witness. In particular the theorem can have $Qb/a^2>1$, beyond any positive-gap coefficient-one bound. It uses the higher-frame incidence and aggregate argument, and actual plane compression as in the linear-$Q$ proof.

Write $A=a-1$, $B=b-1$, $D=Q-1$, $n=\dim\pi_1J_i$, $N=ab$. Since $Q$ is bounded the rounding inequality gives $c>E$, so $p<c$, $H=E-p$. All movement bounds of the linear-$Q$ proof apply, including $H<(1+C_*D)m$ and $C_*-1<1.001Q/a$. We now optimize the choice in fractional pure-arm interpolation beyond the ordinary integer choice.

## Fractional interpolation with half-unit rounding

Set $v=E/B=2+\delta$, $e_0=\lfloor a/v\rfloor$.
- If $2\le Q<2.05$ then $\delta\ge QA/B$ and $e_0\delta\ge(a/v-1)QA/B>1$ by $b\le 23a^2/(20Q)$. Also $0<\delta<.050001$. Choose $e=\lceil\lfloor e_0\delta\rfloor/\delta\rceil$. Then $e_0/2\le e\le e_0$, $\{ev\}=\{e\delta\}<\delta$ and $t=\lfloor ev\rfloor\ge a/2-2$. Thus $(ev-t)/t<.101/a$.
- If $2.05\le Q\le2.95$, then $.05\le\delta<.950001$. Start at $e_0$. If the fractional part is already at most $1/2$, keep it. Otherwise if $\delta\le1/2$ subtract from $e_0$ the least number of steps bringing the fractional part down to at most $1/2$; at most ten are needed, and no wrap occurs. If $\delta>1/2$, subtract from $e_0$ the least number that wraps the fractional part through one, i.e. successively add $1-\delta$ modulo one. At most eleven steps are needed, leaving fractional part less than $1-\delta<1/2$. Then $t\ge a-37$ and $(ev-t)/t<.501/a$.

In either case $t\le a$, $tB\le eE$. Fractional second-arm interpolation and $H<(1+C_*D)m$ give
$$
 m-n\le\frac{B}{L}\big(1+.501/a\big)\big(1+1.001 D/a\big)m.
$$
Thus
$$
 \frac{nL}{am}\ge1-1/a-\big(.501+1.002D\big)b/a^2
 \ge1-1/a-\frac{23}{20}\left(1-\frac{.495}{Q}\right)>.042 .
$$

## Aggregate and actual-plane finish

Suppose $m\ge.36\sqrt N$. Then $n>.014\sqrt{aQ}$ by $L/(a\sqrt b)<1.073/\sqrt Q$. The small-frame incidence of HIGHER_FRAMES applies, since it uses $b\ge2500a$ and $d/(AB)<.000004$, which hold here. Hence $h_0>.95s_0 n$ by $2d/(nB)+2A/(s_0B)<.05$. The aggregate frame proof gives
$$
 (.45/41)s_0nr\le wH
$$
because $n/2>.009\sqrt a$ and $\binom{\lceil n/2\rceil+40}{40}\ge (.009\sqrt a)^{40}/40!>a^3\ge N$ for $a\ge10^{10}$. Now $s_0>5000w/(1.00001L)$ by $s>D w/C_*$ and because both $\lfloor A/3\rfloor$ and $\lfloor B/(2A)\rfloor$ exceed $5000$. Since $ar/L^2>.86Q$, we get a contradiction to $H<1.00001Qm$ via $(.45/41)\cdot5000\cdot.042\cdot.86/1.00001>1.9$. Thus $m<.36\sqrt N$.

Finish with the actual plane compression from the linear-$Q$ proof using $e_0'=\lfloor .8\sqrt N\rfloor$ and the actual pair tangents $B_i$; the selection and compression estimates there use $b\ge2500a$ and $Q\le a/300000$, both still valid. The sequential upper bound in units of $a^2 b$ is now $.822\sqrt{1.15Q/a}+.16<.162$, still below the lower bound $.47$. This excludes the generic defect. As usual a nonzero full ordinary tangent minor has degree at most $2abc$, giving the integer-grid witness by coordinate interpolation.

## Crossing family with both short axes odd

Take integers $j$ sufficiently large, and put $a=20j+1$, $b=176j^2+1$, $c=(8j-1)L$. Then $E=\lfloor ab/(8j)\rfloor$, so $Q\to5/2$ and $Qb/a^2\to 11/10$. These formats are strictly admissible ($c/(ab)\to2/5$), and $2L<E<f(3)$ for large $j$, genuinely negative. Hence the stated result handles an unbounded regime outside both earlier positive-gap coefficient-one conditions and their all-$c$ aspect consequence, which would require $a\ge X^2$ and fails here. No claim is made that every other historical construction is inapplicable.H3EOF
cat >> PROOF.md <<'H3EOF'

[Crossing coefficient one](CROSS_ONE.md) is another independent
higher-layer closure. Its near-denominator interpolation suppresses
the floor loss, and certifies actual negative shapes with (Qb/a^2>1).
