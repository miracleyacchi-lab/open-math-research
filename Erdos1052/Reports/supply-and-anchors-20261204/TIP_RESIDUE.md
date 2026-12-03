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
