# Three forced singleton blocks with exactly six anchors

If a unitary perfect number has exactly six anchors, then $3^1,5^1,7^1$ are complete prime-power blocks. The run beginning at 3 is $(3,5)$. Its binary exponent is even, and every other prime congruent to 2 modulo 3 occurs to an even exponent. This constrains a hypothetical sixth-anchor solution without completing its classification.

Let $T_a=2/(1+2^{-a})$ with $a=v_2(N)$. The published small-exponent classification gives $a\ge11$. The exhaustive [network search](NETWORKS.md) among numbers with greatest prime at most 20000 found none with six anchors. Consequently one path has a label exceeding 20000. Select such a path and denote its root by $x$. Direct prime testing from every odd prime below 1531 shows $x\ge1531$. Delete the entire selected path. The product $G$ over the five other paths satisfies

$$
     2>G>G_0=\frac{4096}{2049}\frac{1530}{1532}>1.996.
$$

Every bound on the five-path product below uses the actual global valuations of the deleted path only through nonnegativity. For a root $b$, an exponent lower bound and a maximal allowed initial prime path determine an upper bound on its factor by the exact telescoping formula. Whenever only the largest few weights are needed, trial division up to root 501 suffices since every larger root contributes less than $502/500$. [Certificate](verify_six_singletons.py) · [Run log](SIX_SINGLETONS_LOG.txt)

## The 3-run

The [missing-prime bounds](MISSING_PRIMES.md) force 3 to occur. If 5 is absent, no block can supply it. The top five weights allowed by this condition belong to $3,7,11,17,31$ and have product $294912/148291<G_0$. Thus 5 occurs. Both 3 and 5 remain in the five small paths. This strengthens the unrestricted implication for missing 5 to at least seven anchors outside the known exceptions.

Write $t_p=v_p(N)$. For $t_3\ge3$ the 3-path has weight at most $56/45$. The top four remaining weights are bounded by $16/13,80/73,12/11,18/17$ at $7,19,11,17$. A separate 5-path contributes at most $26/25$ and fits under this bound as well. The product is less than $G_0$. If $t_3=2$ and 5 is its regular child, $3^2+1=10$ supplies the only allowable 5. Also $5+1=6$ leaves capacity for at most one additional 3. Therefore $t_{19}$ and $t_{17}$, if present, are even: odd exponents would supply an additional 5 from $19+1$ or two additional 3s from $17+1$. The four largest remaining weights under these restrictions are $16/13,12/11,64/61,1448/1387$. Their product times $4/3$ is $23724032/12098801<G_0$.

If 5 is a separate anchor then $t_5\ge2$. The lower bound on $G$ forces $t_3=1$, $t_5=2$, and the three other small roots to be $7,19,11$, all with exponent one. For instance, omitting any of these roots gives the upper bound $(4/3)(26/25)(16/13)(80/73)(18/17)<G_0$. Raising an exponent reduces the upper bounds as recorded in the certificate. Since $5^2+1=26$, a 13 must occur. The only available position is the regular child of 7. The three possible lengths of the 19-ray now give $G=2048/1045,4096/2035,8192/4015$, all outside $(G_0,2)$. The only possibility left is therefore the full singleton path $(3,5)$.

The factor $5+1=6$ consumes the only allowable 3. Hence $a$ is even, and all further bases congruent to 2 modulo 3 have even exponent. Such a base has no regular extension, because its potential child is a multiple of 3 larger than 3.

## The 7-block

With this restriction, the five largest path weights outside $(3,5)$ in descending order are $16/13,80/73,64/61,44/43,320/313$ at $7,19,31,43,79$. The last four times $8/5$ give less than $G_0$. Thus 7 is an anchor among the five retained paths. The case $t_7=2$ is impossible because $7^2+1=50$ supplies two copies of 5.

Suppose $t_7\ge3$. The same weight test forces 13 to be the regular child of 7. It also forces $19$ and $31$ to be anchors of exponent one in the retained paths. Indeed the full possible 7-path contributes at most $(344/343)(14/13)$, and omitting either 19 or 31, or raising either exponent, drops the upper bound on $G$ below $G_0$. The certificate tests these inequalities individually. The five retained roots are now $3,7,19,31,y$. The product of the first four paths is at most

$$
 C=\frac85\frac{344}{343}\frac{14}{13}\frac{80}{73}\frac{64}{61}
   =\frac{5636096}{2836561}.
$$

Thus $y<1+2C/(G_0-C)<421$. If $y\equiv2\pmod3$, its weight is at most $1+1/y^2$. Since $C(1+1/17^2)<G_0$, the only such possibility is $y=11$.

Now $19+1=20$ consumes the only 5. Consequently $5\nmid2^a+1$, so $4\mid a$. On the other hand $2^a+1\equiv2\bmod3$ must have a prime divisor $q\equiv2\bmod3$. It cannot be 11, because $a$ is even and $-1$ is a quadratic nonresidue modulo 11. None of the regular labels outside $(3,5)$ can equal $q$: a path rooted in the class 1 stays there and one rooted in the class 2 has no extension. Since 5 is already supplied, the only remaining possibility is $q=x$. Its exponent is therefore even and its path has length zero. In particular $x>20000$ and this block contributes exactly one factor of 2.

The dyadic costs of the paths at $3,7,19,31,y,x$ are at most $3,4,4,6,7,1$, respectively. For $y$ the certificate checks $v_2(y+1)+L_y\le7$ at every prime $y\le420$. The costs sum to $a+1$, whence $a\le24$. Since $4\mid a$ and $a\ge11$, the values $12,20$ are ruled out by $17\mid2^a+1$ and 24 by $257\mid2^{24}+1$. Each indicated prime is in class 2 modulo 3, so it would have to equal $x>20000$.

It remains to check $a=16$. Here $2^{16}+1=65537$ is prime and hence $x=65537$. For each prime $11\le y\le420$ and each disjoint prefix of the paths at $19,31,y$, the factors apart from $(1+7^{-t_7})(1+y^{-t_y})(1+65537^{-t_x})$ are prescribed. The three remaining powers are tested in nondecreasing order. If $K$ is the currently fixed product and $r$ powers remain, the smallest remaining power $z$ must satisfy $K(1+1/z)^r\ge T_{16}$, a finite search when $K<T_{16}$. At the final power the reciprocal is determined exactly. This enumeration visits 527 geometries and finds no assignment. It excludes every $t_7\ge3$, completing the proof. [Exact enumeration](verify_six_singletons.py)
