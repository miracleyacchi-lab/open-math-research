# Four binary exponents ruled out by a short run-length bound

Suppose a unitary perfect number has exactly five odd anchors. Let its binary exponent be $a$. Then $a$ cannot be 28, 32, 38, or 40. This gives a direct rational and congruence certificate for these rows of the five-anchor classification.

Use the [five-anchor reduction](FIVE_REDUCTION.md). The first two runs are $(3,5)$ and a prefix of $(7,13)$, with all their exponents one. Their odd abundancy is at most $128/65$ and their total dyadic valuation is at most seven. Each other $p\equiv2\pmod3$ has even exponent. A run rooted at $z$, with exponent $t$ and length $l$ in extension steps, has labels $1+2^j(z-1)$, contributes less than $(z+1)/(z-1)$ to odd abundancy, and has dyadic cost $l+v_2(z^t+1)\le l+v_2(z+1)$.

| $a$ | $2^a+1$ factored | Mandatory root $b$ | Possible root $c$ for the largest factor | Divisor of first composite above the largest factor |
|---:|---|---:|---|---:|
| 28 | $17\cdot15790321$ | 17 | 15790321 | 19 |
| 32 | $641\cdot6700417$ | 641 | 3350209 or 6700417 | 19 |
| 38 | $5\cdot229\cdot457\cdot525313$ | 229 | 262657 or 525313 | 5 |
| 40 | $257\cdot4278255361$ | 257 | 2139127681 or 4278255361 | 11 |

The binary factors must all divide the number. To verify the root columns, trace the predecessor $(p+1)/2$ downwards only while it is odd prime. For $b$ the respective first composites below are $9,321,115,129$. For $c$ these composites, below its smallest possible root in each row, are divisible by $1361,5,11,101$, respectively. In each row the $b$ run has at most one extension. For 17, 641 and 257 the first extension is divisible by 3. For 229 the second would be 913, divisible by 11. Every possible $b,c$ is $1\pmod4$. Consequently these two runs together cost at most four dyadic units.

Write $x$ for the remaining root. This designates the remaining run even if its root is already forced by a binary factor. For $b=17$ the root factor is at most $1+17^{-2}$, as its exponent is even and its run has no extension. Otherwise $b\ge229$, so its run factor is at most $230/228$. Every $c\ge262657$. Accordingly, the odd abundancy $G$ of the four runs other than $x$ satisfies

$$
G\le M=\frac{128}{65}\frac{230}{228}\frac{262658}{262656},\qquad
T=\frac{2^{29}}{2^{28}+1}\le \frac{2^{a+1}}{2^a+1}<M\frac{x+1}{x-1}.
$$

Since $M<T$, cross multiplication gives $x<(T+M)/(T-M)<296$. For this fifth run $x\ge11$ and $v_2(x+1)\le8$. It also has at most eight extensions. Indeed if $x>11$ and $l\ge9$, the labels $1+2^j(x-1)$, $0\le j\le9$, must avoid $0\pmod s$ for $s=3,5,11$, since every label exceeds 11. The element 2 generates all three multiplicative groups. Thus unless $x\equiv1\pmod s$, a zero occurs with $0\le j\le s-2$. It follows that $x\equiv1\pmod{165}$. Oddness forces $x\ge331$. The remaining base 11 cannot extend because its putative next label is 21.

The five runs now have total dyadic cost at most $7+4+8+8=27$. Unitary perfection requires exactly $a+1\ge29$, a contradiction. The prime factors in the table can all be confirmed by division up to their square roots. The proof allows arbitrary odd exponents and uses the bound on the fifth root only after proving it from the other four.

[FiveHighBinary.lean](FiveHighBinary.lean) checks the cleared rational cut, the existence of a proper factor among the first ten proposed labels for every odd root in the remaining interval, and the final dyadic contradiction. Its assumptions are the rational cut, primality of the actual labels, divisibility by the dyadic contribution of the root, and the bound eleven for the four other costs. The prime factorizations and mandatory root choices in the table are the separate integer certificate above.
