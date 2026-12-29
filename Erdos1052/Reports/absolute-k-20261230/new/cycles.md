# The only directed cycle of free rows is the pair with components 9 and 5

Use the graph of [paths.md](paths.md). The conclusion only assumes a finite collection of powers $q^{e_q}$ of distinct odd primes. The arc $q\to p$ is drawn if $q^{e_q}+1=2p$ with $p$ among the bases.

## Proof

On a cycle $u(q)=\operatorname{odd}(q-1)$ is constant, since each arc multiplies it by the odd part of $1+q+\cdots+q^{e_q-1}$. At least one exponent exceeds 1 because ordinary arcs strictly decrease. At a repeated base $q$ on the cycle freeness forces $e_q=2^d$ with $d\ge1$. Constancy forces $d=1$, since otherwise $(q^2+1)/2>1$ divides the odd multiplier. Consequently $q+1=2^l$ for $l\ge2$. Then $q=2u(q)+1$, determining the unique repeated base on the cycle, and $l$ is prime because $2^l-1$ is prime.

All steps after that first arc until return are ordinary. The bases reached after $j$ steps are
$$
 p_j=1+\frac{q^2-1}{2^j}=1+2^{l+1-j}(2^{l-1}-1).
$$
They return to $q$ exactly at $j=l$. Each $p_1,\ldots,p_l$ must be prime.

Suppose $l\ge11$. The powers $2^1,\ldots,2^{10}$ run over the nonzero residues modulo 11, since $2^5\equiv-1$ and $2^2\not\equiv1$. If $11\nmid 2^{l-1}-1$, one of the displayed $p_j$ is a multiple of 11 larger than 11. Hence $10\mid l-1$. Write $X=2^{(l-1)/5}$. Then
$$
 p_2=X^{10}-X^5+1
 =(X^2-X+1)(X^8+X^7-X^5-X^4-X^3+X+1).
$$
Both factors exceed 1, since $X\ge2$ and $X^{10}-X^5+1>X^2-X+1$. This is impossible.

For $l=3,5,7$ the values of $p_1$ are $25,481=13\cdot37,8065=5\cdot1613$, all composite. For $l=2$ the vertices are $3\to5\to3$ with $e_3=2$ and $e_5=1$. These rows occur in $90$. $\square$

## Consequences without a bound on $B_h$

For a solution with $D$ nonfree rows there are exactly $D$ free paths and at most **one** cycle. If $D=0$, the odd part is therefore $3^2\cdot5$, and the 2-adic valuation equation gives $a=1$. Conversely $90$ is a solution with $D=0$. Since $D=0$ also forces $W=0$, the only solutions with $W=0$ have $D\le1$ and the possible nonfree row is $3$. The case $W=0$ is discussed separately in the summary.

The same obstruction works before a cycle closes. For $q=2^l-1$ prime with $l\ge11$ and exponent two, the first ten bases $1+(q^2-1)/2^j$ cannot all be prime. Indeed their ten consecutive powers of two give the same test modulo 11 and the same obstruction at $p_2$. Thus there are at most nine free arcs in a block starting at such a square and continuing through ordinary bases.

With $D$ bounded, the uniform tail estimate in Section 1 of [rays.md](rays.md) now holds with $D+1$ in place of the number of paths and cycles, without any bound on $B_h$. Its Sections 2 and 3 still produce finitely many infinite paths in a hypothetical infinite family with bounded $D$. Only the growth and length estimates on those paths require further hypotheses.
