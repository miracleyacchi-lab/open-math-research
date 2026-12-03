# A large-label restriction at five anchors and completion of one missing run

**Proposition.** If a unitary perfect number has exactly five anchors, then its factorization contains $3^1$, $5^1$, and $7^1$ as complete prime-power blocks. Its $3$-run is $3,5$, its binary exponent is even, and every odd base congruent to 2 modulo 3 has even exponent except 5 itself. If 13 is not a regular child of 7 then 19 is an anchor. These restrictions enter the [complete five-anchor classification](FIVE_BINARY.md).

By the [network enumeration](NETWORKS.md), some run must contain a label above 20000. Its root $x$ is at least 1531. Deleting this run leaves four runs with combined odd abundancy
$$ G> (4096/2049)(1530/1532)>1.996. $$
Here $a\ge11$ follows from the published low-exponent classification; [FOUR_NETWORKS.md](FOUR_NETWORKS.md) gives both cutoff arguments. The [missing-prime lemma](MISSING_PRIMES.md) ensures that 3 and 5 are present. Both lie among the remaining four runs. Unless the 3-run is $3,5$ with both exponents one, its contribution is at most $4/3$. If 5 itself is an anchor it has exponent at least two and contributes at most $26/25$. Among other roots the run at 7 is at most $16/13$, the one at 19 is at most $10/9$, and all other roots at least 11 give at most $12/11$. For the last inequality check 11,13,17 directly, and apply $(b+1)/(b-1)$ from $b=23$ onwards. Consequently a damaged 3-run would give $G\le(4/3)(16/13)(10/9)(12/11)=2560/1287<1.996$. Therefore $3,5$ are both singletons on this run.

Since $5+1=6$ consumes the entire target at 3, all other sources avoid 3. Thus $a$ is even and every remaining $p\equiv2\pmod3$ has even exponent. Among the roots other than $3,5$ the four largest permissible single-run upper bounds in descending order are
$$ (7,16/13),\quad (19,80/73),\quad (31,64/61),\quad (43,44/43). $$
To check the list, examine odd primes up to 89 by trial division on their runs and impose an exponent of at least two if the root is $2\pmod3$ or not an anchor at exponent one. All roots $b\ge 89$ have $(b+1)/(b-1)\le45/44<44/43$. The prime 79 has maximal contribution $320/313<44/43$. If 7 is absent from the four runs, $G\le(8/5)(80/73)(64/61)(44/43)<1.996$. If its exponent is 2, $7^2+1=50$ oversupplies 5. If its exponent is at least three its run contributes at most $(344/343)(14/13)$, giving $G\le5636096/2836561<1.987$. Thus $7$ has exponent one. If it has no regular child 13 and 19 is not an anchor in the four small runs, the bound $G\le(8/5)(8/7)(64/61)(44/43)<1.996$ supplies the last assertion.

## Exact recovery of the last root

Let $A$ consist of the full binary block and any specified collection of complete odd runs, and suppose adjoining exactly one further run completes a solution. Use coprime positive integers $r,s$ with $r/s=2A/\sigma^*(A)>1$. Write $x$ for the last root, $v$ for its exponent and $l$ for its number of regular extensions. Telescoping and clearing denominators give exactly
$$
 x^{v-1}\bigl(2^l(r-s)x-r(2^l-1)\bigr)=s2^l .
$$
The dyadic valuation of the last run is $l+v_2(x^v+1)$, so $s$ is odd and $0\le l<v_2(r)$. For $l=0$, the equality reduces to $r-s=1$ and $s=x^v$. For $l\ge1$ put $X_0=r(1-2^{-l})/(r-s)$. If $v=1$ then $x=X_0+s/(r-s)$ is determined exactly. If $v\ge2$, then
$$
 0<x-X_0=\frac{s}{(r-s)x^{v-1}}\le\frac{s}{(r-s)x}
 <\frac{s}{r(1-2^{-l})}<2.
$$
Hence $x$ must be the least odd integer strictly above $X_0$. For either candidate the displayed integer identity determines $x^{v-1}$, and the primality and disjointness of every required label remain to be checked. This gives at most two root candidates at each positive length, independent of the global largest allowed prime. It also shows $x^{v-1}\mid s$.

[verify_last_run.py](verify_last_run.py) implements this completion. Removing each run separately from each of the five known numbers recovers all twelve omitted runs, including the repeated anchor at 5 and both multi-step extensions from 79 in Wall's number. The [five-anchor certificate](FIVE_BINARY.md) bounds the binary exponent and uses the mandatory binary supply to finish the remaining configurations.
