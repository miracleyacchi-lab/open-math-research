# An explicit bound for the charge of an odd five-source endpoint

In an exact FiveSupport solution, suppose $e$ is odd and a positive-charge run ends at a prime divisor of $5^e+1$. If $w=v_5(b+1)>0$ is its root charge, then
$$
7w\le 2e-4.
$$
The general bound [obtained by successive congruences](TIP_RESIDUE.md) gives a stronger leading coefficient and an unspecified additive constant. The inequality here is explicit for every such endpoint.

All ordinary primes in this model have exponent one. Since $3\mid5^e+1$, no other source can supply 3. Every ordinary prime different from 3 is consequently 1 modulo 3, and 3 cannot divide the odd ordinary factors of $b+1$. Let $c$ be the end of the run, with $L$ extension steps. The positive charge makes the would-be third extension composite, so $L\le2$. For $L=0,1,2$ the endpoint is $4,2,3\pmod5$, respectively. For a prime $c\mid5^e+1$, the order of 5 modulo $c$ has two-adic valuation one since $e$ is odd. For $L=1$ or $2$, quadratic reciprocity and Euler's criterion would give $(5/c)=-1$, forcing $v_2(c-1)=1$. Yet $c-1=2^L(b-1)$ is divisible by 4. Hence $L=0$. Quadratic reciprocity now gives $(5/c)=+1$, so $c=b\equiv1\pmod4$ and $h=v_2(b+1)=1$. Writing $b+1=2J5^w$ with ordinary factors of $J$ all $1\pmod3$, reduction modulo 3 shows $w$ even.

Put $x=5^w\ge25$, $B=2J$, and $y=5^{e-2w}\ge5$, using the general inequality $e\ge2w$ and oddness of $e$. Then $c=Bx-1$. As $b\equiv1\pmod{12}$, the cofactor $k=(5^e+1)/c$ is $6\pmod{12}$. Also $k\equiv-1\pmod x$ and $x\equiv1\pmod{12}$. Thus $(k+1)/x\equiv7\pmod{12}$ and $k\ge7x-1$. It follows that
$$
B\le\frac{yx+7}{7x-1}\le y/6,
$$
the second inequality following from $y(x-1)\ge42$. Since $c\mid B^2+y$, we have $x\le B+y/B+1/B<y$. Thus $t=y/x=5^{e-3w}$ is an integral odd power of 5, initially at least 5.

Consider
$$
n=\frac{B^2+tx}{Bx-1}
  =\frac{B/x+t/B}{1-1/(Bx)}
  \le\frac{50}{49}\left(\frac16+\frac12\right)t<t.
$$
This is a positive integer. Modulo 3 the numerator is zero and the denominator is one. Modulo 4 the numerator and denominator both equal one. Thus $n\equiv9\pmod{12}$ and $n\ge9$. As $t$ is an odd power of 5, $t\ge125$.

The two positive integers $B$ and $nx-B$ sum to $nx$ and have product $tx+n$. Their smaller member $r$ satisfies
$$
r\le 2t/n+2/x<t/4,\qquad x(nr-t)=r^2+n.
$$
The coefficient $nr-t$ is a positive integer, so $x\le r^2+n$. Suppose $x\ge t^2/25$. Then $r/x<25/(4t)\le1/20$, and the same equation gives
$$
r=\frac{t+n/x}{n-r/x}<\frac{(26/25)t}{9-1/20}<t/8.
$$
Consequently $x<t^2/64+t<t^2/25$ since $t\ge125$, a contradiction. We conclude $x<t^2/25$. Both $x$ and $t^2$ are even powers of 5, so $x\le t^2/625$. This is precisely $7w\le2e-4$.

For any known solution represented in the FiveSupport model with the actual hub 5 and odd hub exponent, the exponent is one. Its five-source is 6 and its only ordinary five-source prime is 3, with zero five charge. Wall's example has even hub exponent four. Thus the positive-charge hypothesis has not removed a known solution.
