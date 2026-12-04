# Exact small gaps in the two single-source closures

For an arbitrary ordinary vertex $p$ descended from $5^e+1$ let $w=v_5(p+1)>0$. The only instance of $e-2w\le2$ is
$$
(e,p,w)=(4,79,1).
$$
In the closure of $2^a+1$, for $h=v_2(p+1)\ge3$ and $a\ge7$, the only instance of $a-2h\le4$ is $(a,p,h)=(10,7,3)$. These assertions allow arbitrary path depths, multiplicity and collisions. They classify an equality in a local charge bound, not all integer solutions. The $e=4$ exception is present in Wall's unitary perfect number.

## Reduction for the five source

Use the [all-depth determinant](ANCESTOR_BOUND.md), with $d=e-2w\ge1$, $x=5^w$, $S=(p+1)/x$, and $y=5^e+1=Ap-B$. The coefficient $A$ is even because the top cofactor $k=y/c$ at the source prime $c$ is even. The integer $S$ is even as well. Thus $SA=5^d x+Q$ gives $Q\equiv3\pmod4$. We also have
$$
1\le Q\le5^d x/(x-1),\qquad k\mid Q^2+5^d .
$$
If $d=1$, $Q\le25/4$, forcing $Q=3$. Here $e$ is odd and $c\ge p\ge9$, so $3\mid k$. This contradicts $k\mid14$.

Let $d=2$. The case $e=4$ is checked below. Otherwise $x\ge25$ and
$$
Q\in\{3,7,11,15,19,23\},\qquad k\mid Q^2+25\le554.
$$
If $v_2(e)=1$, then $13\mid5^e+1$ and $c\ge2x-1>13$, hence $13\mid k$. This would require $Q\equiv\pm1\pmod{13}$, absent from the displayed list. If $v_2(e)=2$ and $e>4$, then $313\mid5^e+1$, $w\ge5$, and $c\ge2x-1>313$. But the even number $Q^2+25\le554$ has no factor 313. Finally, if $8\mid e$ and $e$ has an odd prime factor $j$, the two factors of $5^e+1$ from $5^{e/j}+1$ and its quotient are both at least $5^{e/j}+1\ge5^8+1$. The cofactor $k$ must be at least that large, which is impossible. Only $e=2^\nu$ remains.

For $\nu\ge3$, the determinant gives the necessary smoothness condition
$$
5^{2^{\nu-1}+1}+Q = SA,\qquad \text{all prime factors of }SA\le1250.
$$
Indeed $w=2^{\nu-1}-1$, $S\le50$, and every factor making up $A$ is smaller than $2\cdot5^{2d}=1250$.

## An elementary bound for the remaining powers of two

For $\nu\ge4$ we have $5^{2^{\nu-1}}\equiv1\pmod{32}$ since $5^8\equiv1\pmod{32}$. Hence $SA\equiv5+Q\pmod{32}$. The six possible values $8,12,16,20,24,28$ all have dyadic valuation at most four. The coefficient $A$ is the product of the even top cofactor $k$ and all the even ordinary transition multipliers. Thus that product has at most four factors, each smaller than 1250. Since $S\le50$,
$$
5^{2^{\nu-1}+1}<SA<50\cdot1250^4<5^{21}.
$$
This excludes $\nu\ge6$. For $e=16$, the prime $2593$ divides $5^{16}+1$; for $e=32$, the prime $641$ divides $5^{32}+1$. In each case this prime and its cofactor both exceed 554. Any top prime $c$ of the source would therefore have $k=(5^e+1)/c>554$, contrary to the determinant. The two primality tests use division up to 50 and 25, respectively, and both modular tests use repeated squaring. [Exact arithmetic checks](verify_two_gap.py).

At $e=8$ the closure consists of $3,17,383,11489$; none has $w=3$. At $e=4$ it consists of $79,157,313$, with the unique charge $w=1$ at 79. In particular every positive five charge in odd exponent closures satisfies $2w+3\le e$, and in even exponent closures other than $e=4$ it satisfies $2w+4\le e$.

## Binary gaps

For $d=a-2h\ge1$ let $x=2^h$, $t=2^d$. The determinant bound yields $S\le2t$, $Q\le8t/3$, and every transition multiplier and top cofactor are below $9t^2$. As $S$ is odd and $Q<2^{h+d}$, $SA=2^{h+d}+Q$ implies $v_2(A)=v_2(Q)$. Every ordinary transition is even, so their number is at most $\lfloor\log_2(8t/3)\rfloor$. Including the source cofactor gives the completely explicit bound
$$
2^{h+d}<SA<2t\,(9t^2)^{1+\lfloor\log_2(8t/3)\rfloor}.
$$
For each possible $h,d,S,Q$ first compute $A=(t x+Q)/S$ and $B=Qx-A-1$, retaining only integral $A>0$ and $0\le B<A$. To move upward from a label $p$ with $2^a+1=Ap-B$, choose an even divisor $m<9t^2$ of $A$, put $p'=mp-1$, $A'=A/m$ and $B'=B-A'$. Retain $0\le B'<A'$. The process terminates as $A$ decreases. At $B=0$ a genuine path must finish at the source with odd cofactor $A<9t^2$. Conversely all actual paths are retained before tests of primality. The verifier rejects any path containing a label with a tested proper divisor. For $d=1,2,3,4$ it reaches respectively $2,3,6,11$ integer paths before this primality test. The only survivor is $2^{10}+1=25\cdot41$ with $41+1=6\cdot7$ and $v_2(7+1)=3$. [Exact binary path enumerator](verify_binary_small_gaps.py).
