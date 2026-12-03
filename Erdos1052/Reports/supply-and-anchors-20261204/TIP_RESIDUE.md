# An exact recurrence for the positive gap at an ordinary prefix

Fix one odd exceptional prime $\ell$ and the binary prime. Consider a downward-closed prefix of ordinary singleton vertices in an exact solution. Every ordinary child already used by a prefix vertex has a unique ordinary supplier. Let $P$ be the product of the ordinary labels in the prefix not yet supplied by a successor in the prefix. Let $H=\sum v_2(p+1)$ and $W=\sum v_\ell(p+1)$ over the prefix. Cancelling all internally supplied labels gives
$$ F=\prod_p(1+1/p)=2^H\ell^W/P.$$
For a nonempty prefix $H\ge1$. The integer $E=P-2^{H-1}\ell^W$ is positive since $F<2$, and is coprime to $P$ since $P$ is coprime to $2\ell$.

Attach a fresh root with $b+1=tJ$, $t=2^h\ell^w$, where $J$ is the product of consumed labels dividing $P$. Then attach $L$ ordinary extensions $b_{i+1}=2b_i-1$ starting at $b_0=b$. Each attached vertex has all its ordinary children already available. The new unspent label is $2^L tJ-(2^{L+1}-1)$. Hence
$$
 E'=2^L tE-(2^{L+1}-1)P/J,\qquad
 \gcd(E,E')=\gcd(E,2^{L+1}-1).
$$
In particular **consecutive gaps are coprime if ordinary primes are added one at a time**, independently of how many children an individual prime consumes. This recurrence also applies to compatible batches of full paths in increasing order of their starting labels.

At completion let $e$ and $a$ be the two proposed primary exponents, put $b_0=v_\ell(2^a+1)$ and $c=v_2(\ell^e+1)$, and impose the exact valuation equations $a=H+c-1$, $e=W+b_0$. For a constructed ordinary support with the incidence conditions above, the final multiplicative equality is equivalent to the additive equation
$$2^c\ell^{b_0}E=2^a+\ell^e+1.$$
Indeed the multiplicative equality, after cancellation, is $2^c\ell^{b_0}P=(2^a+1)(\ell^e+1)$; substituting $P=E+2^{H-1}\ell^W$ cancels $2^a\ell^e$. For $\ell=5$, $c=1$ at every positive exponent and $a=H$. If there are no ordinary primes, this formulation of $E$ is unnecessary; the multiplicative identity is checked directly. The gcd recurrence constrains prefixes at arbitrary depth but does not prevent reaching the final equality for arbitrarily large exponents.

## Cofactors of an endpoint supplied by an original source

Consider any of the singleton runs in an exact repeated-five support. Its starting label has $b+1=2^h5^wJ$, its last label is $c=2^L(b-1)+1$, and all $L$ extensions have dyadic cost one. These estimates allow all lengths $L$, independent of the total number of anchors.

If $c\mid5^e+1$, let $k=(5^e+1)/c$. Since the total five-adic supply is $e$, $w\le e$. Replacing $c$ by its expression gives
$$ 5^w(k2^{h+L}J-5^{e-w})=k(2^{L+1}-1)+1. $$
The integer in parentheses is positive. Since $b\ge3$, $c\ge2^{h+L-1}5^wJ$, and consequently
$$
 5^w\le2^{L+1}k\le\frac{4(5^{e-w}+5^{-w})}{2^hJ}
 \le 2(5^{e-w}+1)<5^{e-w+1}.
$$
Thus **$2w\le e$** whenever the five-source supplies the upper end of the run, including when its five-adic contribution occurs arbitrarily far below that endpoint. For $w>0$, the same estimate retains the extra cost $2^hJ$.

If $c\mid2^a+1$, take $k=(2^a+1)/c$ and $H_0=a-h-L\ge0$. In this case
$$2^{h+L}(k5^wJ-2^{H_0})=k(2^{L+1}-1)+1.$$
This yields $2^h\le2k$ and $k\equiv1\pmod{2^L}$. In particular if $k>1$, then $k\ge 2^L+1$. Combining with the lower bound on $c$ gives
$$
 2^a+1\ge 2^{h+L-1}5^wJ\max(2^{h-1},2^L+1).
$$
If $k=1$ and $H_0\ge1$, the equation gives $h=1$ and $b=2^{H_0+1}+1$. A positive extension would also make $2^{H_0+2}+1$ prime, impossible since for $t\ge1$ primality of $2^t+1$ requires $t$ to be a power of two, and $H_0+1\ge2$. So $L=0$ in this exceptional case.

## Concentration at a tip dividing the five-source

Suppose the ordinary chain has root $b+1=A5^w$ with $A=2^hJ$, $h\ge1$, and $w>0$, and that its final prime $c$ divides $5^e+1$. Write $x=5^w$, $B=2^L A$, $D=2^{L+1}-1$, so $c=Bx-D$. Then
$$
L\le2,\qquad 3w\le e+1,\qquad 7w\le2e+6.
$$
These bounds concern the root valuation of a chain ending at an actual prime divisor of the original source.

The third extension would be $1+8(b-1)\equiv0\pmod5$, and exceeds 5, so $L\le2$. From the preceding cofactor bound, $A5^{2w}\le4(5^e+1)$, $e\ge2w$, and $A\le4\cdot5^{e-2w}$ by integrality. Set $d=e-2w$. Eliminating $x$ between $c=Bx-D$ and $c\mid5^d x^2+1$ gives
$$
c\mid B^2+5^dD^2,\qquad
x\le B+5^dD^2/B+D/B.
$$
As $L=0,1,2$, $B\le16\cdot5^d$, $D^2/B\le49/8$ and $D/B\le7/8$. The right side is strictly below $25\cdot5^d$. Thus $w\le d+1$. Also $e=2w$ is impossible for positive $w$. It would give $w=1$, $e=2$, $A=2$ or 4, with possible endpoints $9,17,33,19,37,73$, none a divisor of 26.

For the last inequality put $t=5^{e-3w}$. The first bound on $w$ gives $t\ge1/5$. The positive integer
$$
n=\frac{B^2+txD^2}{Bx-D}
  =\frac{B/x+tD^2/B}{1-D/(Bx)}
  <27t
$$
satisfies this estimate because $B/x\le16t$, $D^2/B\le49/8$, and $D/(Bx)\le7/40$. The quadratic equation for $B$ reads
$$
B(nx-B)=txD^2+nD.
$$
Its positive integer roots are $B$ and $nx-B$. The smaller, $r$, is at most $2(txD^2+nD)/(nx)$, hence $r\le98t/n+14/x\le112t$ because $n\ge1$, $x\ge5$ and $t\ge1/5$. Substituting $r$ for $B$ yields
$$
x(nr-tD^2)=r^2+nD.
$$
The positive difference in parentheses is at least $1/5$: the only nonintegral allowed value of $t$ is $1/5$. Therefore
$$
x\le5(r^2+nD)\le5(112^2+945)t^2<5^7 t^2.
$$
Since $x=5^w$ and $t=5^{e-3w}$, strictness and integrality give $7w\le2e+6$. This bounds the limiting ratio by $2/7$, without a height bound on $J$ or on $c$.

## A further cofactor elimination

In the same setting every positive-charge run whose endpoint divides \(5^e+1\) satisfies
\[
                       11w\le3e+O(1).
\]
The constant is absolute. Retain \(x,t,D,n,r\) above, for which \(n<27t\), \(r\le112t\), \(1\le D\le7\), and \(x<5^7t^2\). The case \(t=1/5\) therefore bounds \(x\) absolutely. If \(t\ge x/378\), then \(w\le e-3w+\log_5 378\) already. In the remaining case \(1\le t<x/378\), both \(t\) and \(x\) are powers of 5 and \(t\mid x\). Set
\[
 z=t^2/x,\qquad v=(r^2+nD)/x=nr-D^2t.
\]
Here \(v\) is a positive integer and \(z>5^{-7}\). The bounds on \(r,n\) give \(v\ll z+1\ll z\). Also \(nr=v+D^2t\ll t\), since \(z<t\). Because \(nD<189t<x/2\), the equality \(r^2=xv-nD\) gives \(r\ge\sqrt{x/2}\). It follows that \(n\ll t/\sqrt{x}=\sqrt z\).

Reducing \(v\equiv nr\pmod t\) and \(r^2+nD=xv\equiv0\pmod t\) yields
\[
 t\mid v^2+Dn^3 .
\]
The positive integer on the right is \(O(z^2+z^{3/2})=O(z^2)\). Hence \(t\ll t^4/x^2\), or \(x^2\ll t^3\). Taking logarithms to base 5 gives the assertion. The argument was independently checked.

## A further congruence for the endpoint valuation

In the same setting, $81w\le22e+O(1)$, with an absolute additive constant. Keep the preceding notation $x=5^w$, $t=5^{e-3w}$, $D\le7$, $v=nr-D^2t>0$. We use the preceding bounds $x^2\ll t^3$, $v\ll z$ and $n\ll\sqrt z$ where $z=t^2/x$. The last two were proved in the range $x\ge378t$, $t\ge1$. Outside that range, $t=1/5$ bounds $x$ absolutely, or $x<378t$ directly gives the stated conclusion. We therefore work in this range.

Put $u=x/t$, so $t=uz$, and $z\gg u$. We can assume $z$ is an integer. Indeed $t$ and $x$ are powers of 5, and if $z<1$, then $u\ll z<1$ bounds both $t=uz$ and $x=ut$ by absolute constants. Also $u$ is an integer since $x\ge t$. The integer $M=\min(u,z)$ divides $u,z,t$, and $M\gg u$.

Use the two positive integers
$$
s=\frac{v^2+Dn^3}{t}=n^2uv-2D^2v-D^4t,\qquad
j=\frac{s+2D^2v}{u}=n^2v-D^4z.
$$
The displayed identities follow by expanding $xn^2v=(D^2t+v)^2+Dn^3$. The bounds on $n,v$ give $s\ll z^2/t=z/u$ (here $z\ge1$) and then $j\ll z/u$. Modulo $M$ we have
$$
s\equiv-2D^2v,\qquad j\equiv n^2v,\qquad v^2\equiv-Dn^3.
$$
Consequently $s^2\equiv-4D^5n^3$, $s^7\equiv128D^{17}n^9v$, and $j^3\equiv-Dn^9v$. In particular $M$ divides the positive integer $s^7+128D^{16}j^3$. Since $z/u$ is bounded below by a positive absolute constant, it follows that $u\ll(z/u)^7$. Substitution gives $x^{15}\ll t^{22}$. Taking logarithms to base 5 proves $81w\le22e+O(1)$. This last inequality gives $\limsup w/e\le22/81$ for any sequence of such positive-charge endpoints with $e\to\infty$.

## Three charged endpoints

If at most three positive-charge singleton runs end at primes dividing the original five-source, their combined root charge is at most $66e/81+O(1)$. Every regular extension contributes zero five-adic valuation, as its shifted value is twice its ordinary predecessor. The two external sources contribute $b_0=v_5(2^a+1)$ in total. Thus the remaining singleton runs must supply at least $5e/27-b_0-O(1)$ between their roots. This implication allows arbitrary run lengths, cofactor sizes and numbers of remaining runs. A bound on the number of positive-charge endpoints dividing the original five-source would require a separate argument.

## The length of a charged run supplied by the five-source

Take a run of ordinary singleton primes as above, with positive root charge. Write $\nu=v_2(e)$ and let $c$ denote the tip dividing $5^e+1$. There is a length restriction independent of all size estimates:
$$
\begin{array}{c|c|c}
 L&c\bmod 5& v_2(b-1)+L\\\hline
 0&4&\ge\nu+2\\
 1&2&=\nu+1\\
 2&3&=\nu+1 .
\end{array}
$$
Indeed $c=1+2^L(b-1)$ and $b\equiv4\pmod5$. A third extension would be composite. Since $5^e\equiv-1\pmod c$, the order of 5 modulo $c$ has dyadic valuation exactly $\nu+1$. Quadratic reciprocity gives $(5/c)=(c/5)$. In the first row 5 is a square, so its order divides $(c-1)/2$. In the other rows it is a nonsquare, so its order has the full dyadic valuation of $c-1$. This proves the table.

For odd $e$, only $L=0$ survives. In an exact two-source singleton support the root 3 is already supplied by $5^e+1$. Consequently all other ordinary prime labels are $1\bmod3$: a label $2\bmod3$ would supply a second copy of 3. The charged root has $h=1$ and $b+1=2\cdot5^wJ$. No factor of $J$ is 3 and every prime divisor of $J$ is $1\bmod3$. Reduction modulo 3 shows that $w$ is even. In particular $b\equiv49\bmod300$ since $b\equiv1\bmod12$ and $25\mid b+1$. For $e\equiv2,6\bmod8$, only $L=0,1$ can occur. For $e\equiv4\bmod8$, all three lengths are potentially permitted; Wall's actual path $79,157,313$ realizes $L=2$ at $e=4$.

The [integer check](check_endpoint_lengths.py) tested the local length table for all prime paths up to endpoint 25000 and $1\le e\le256$. It found 103, 16 and 37 admissible triples in the three rows respectively. It also checked the unitary-divisor equation on all five known examples and applied the extra hypotheses where appropriate.

## Joint cofactor cost for the odd five-source

Work in an exact repeated-five support with odd $e\ge3$. Select any nonempty set of $j$ distinct five-source tips belonging to positive-charge runs. Write $s$ for their minimum root charge, $P$ for their product, and $k=(5^e+1)/P$. The preceding lemma gives $s\ge2$, $P\equiv(-1)^j\pmod{5^s}$, $P\equiv1\pmod{12}$. Since $e\ge s$ and $5^e+1\equiv6\pmod{12}$, the positive cofactor satisfies
$$
 k\ge\begin{cases}7\cdot5^s-1&j\text{ odd},\\5\cdot5^s+1&j\text{ even}.\end{cases}
$$
Indeed $k=n5^s+(-1)^j$, and $5^s\equiv1\pmod{12}$ since $s$ is even. Thus $n\equiv7$ or $5\pmod{12}$ respectively and $n>0$.

Now take all $j$ such tips, allowing $j=0$ with $P=1$. The odd prime 3 occurs exactly once in $5^e+1$ by the singleton condition, and 2 occurs once for every $e$. Thus $Q=(5^e+1)/(6P)$ is a squarefree product of distinct five-source tips other than 3. Each belongs to a run having zero root charge: every ordinary label in the original source must be an unspent tip by unique supply. As $e\ge3$ and all positive charges are even,
$$6Q\equiv(-1)^j\pmod{25}.$$
In particular $Q\equiv\pm4\pmod{25}$, so at least one of its prime factors is outside $\{1,-1\}\bmod25$.

If $j$ is odd, $Q\equiv4\pmod5$. No prime dividing $Q$ is $4\bmod5$: such a label has positive charge and cannot be a regular extension, since then $c+1=2p$ would force $p=5$ and $c=9$. Hence at least two distinct factors $z\mid Q$ are $2$ or $3\bmod5$. For each, 5 is a nonsquare modulo $z$ and $v_2(\operatorname{ord}_z5)=1$, giving $v_2(z-1)=1$. Such a prime is the root of its run because a regular extension of an odd prime is $1\bmod4$. Its cost $h=v_2(z+1)$ is at least 2. All ordinary divisors of $z+1$ are $1\bmod3$ by the uniqueness of the original 3 and the charge is zero, so $h$ is odd. The two roots therefore consume at least six units of binary valuation together. This statement applies at arbitrary anchor count; it makes no density assumption on the source primes.

More precisely, if $n_2,n_3$ count the factors of $Q$ in residues 2 and 3 modulo 5, then $2^{n_2-n_3}\equiv4\pmod5$ when $j$ is odd. Hence $n_2-n_3\equiv2\pmod4$: two roots of the same nonresidue class are necessary. The [Lean congruences](EndpointCofactor.lean) check the two coefficient bounds and $Q\bmod25$. The [odd-exponent refinement](ODD_ENDPOINT_BOUND.md) gives the fully explicit $7w\le2e-4$.

For a local example, $1549=2\cdot5^2\cdot31-1$ divides $5^{43}+1$, with $w=2$. The same source includes $9547\equiv3\pmod8$, $9547\equiv2\pmod5$. This violates the required dyadic cost for a nonresidue tip other than 3. Exclusion of that exponent also follows from the existing [certificate via the divisor 11 of 9548](../../Research/legacy/erdos1052-e67-pratt-correction/diagnostics/ERDOS1052_H2_ODD_EXPONENT_OBSTRUCTION.md).
