# No unitary perfect number has exactly four anchors

Together with the [three-anchor classification](NETWORKS.md), the unitary perfect numbers with at most four anchors are exactly $6,60,90,87360$. The definition of an anchor counts every repeated odd base, and also each singleton odd prime $p$ for which $(p+1)/2$ is not an odd prime.

The established classifications of the binary exponent $a\le10$ give the four numbers above. Their odd anchor counts are respectively $1,1,1,2$. Assume $a\ge11$ and exactly four anchors. The [three-run abundancy gap certificate](FOUR_ANCHOR_GAP.md) bounds every anchor by 107049. The [exact supply network search](NETWORKS.md) has already exhausted every solution with largest prime factor at most 20000. We exclude larger labels below. [Subbarao, Cook, Newberry and Weber, Theorems 1–2](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf#page=3)

Let $x$ be the root of any run containing a label above 20000. Starting from each odd prime root less than 1531, the first composite on its path occurs before any label exceeds 20000. The least root whose path reaches this threshold is 1531, on the run $1531,3061,6121,12241,24481$. Write $G$ for the product of the three other run abundancies. The exact odd abundancy equals $T_a=2^{a+1}/(2^a+1)$. The inequality $F_x<(x+1)/(x-1)$ gives
$$
 2>G> T_{11}\frac{1530}{1532}=\frac{4096}{2049}\frac{1530}{1532}>\frac{256}{129}.
$$
The [three-run argument](NETWORKS.md) applies to any three disjoint runs with such a product. They contain the exact singleton run $3,5$, and their two other roots $b<c$ are odd primes $7\le b<c<259$. In particular $x$ is distinct from all their labels, each of which is at most 457.

Let $l_b,l_c$ count extensions following the roots. For these two roots and their prefix lengths, put
$$
 C=\frac85\frac{2^{l_b}b}{1+2^{l_b}(b-1)}\frac{2^{l_c}c}{1+2^{l_c}(c-1)}.
$$
Their exact three-run product is $G=C(1+b^{-t})(1+c^{-u})$. First discard $C\ge2$. Given the parity of $t$, its smallest permitted value is 2 if even and otherwise 1 or 3, depending on whether $(b,1)$ is an anchor. The same rule applies at $c$. Substituting both smallest choices gives an upper bound for $G$. Discard it when below the displayed lower threshold. Among every disjoint pair of small supports and both parities, 24 choices remain. The comparison permits equality at the threshold and thus can only keep extra cases.

Let $l_x$ count the remaining run's extensions. Define $h(p,v)=1$ for even $v$ and $h(p,v)=v_2(p+1)$ for odd $v$. The dyadic valuation gives
$$ a=2+l_b+l_c+l_x+h(b,t)+h(c,u)+h(x,v). $$
Every regular extension costs one, and the singleton blocks 3 and 5 together cost three. Enumerating both parities of $v$ and every prime $1531\le x\le107050$ uses the preceding upper bound conservatively. Retain only prefixes ending above 20000. Their number is 9232. There are 176684 combinations with $a\ge11$, all with $11\le a\le26$. For each case, every prime of the binary supply $2^a+1$ must be among the four paths. Moreover $9$ and $25$ cannot divide that supply since 3 and 5 have exponent one. None passes these necessary conditions. This eliminates all four-anchor configurations beyond the bounded search.

The standard-Python certificate runs from this directory with the command below. It verifies prime labels by trial division and checks the binary supply by successively removing the candidate primes from $2^a+1$. Its integer cutoff bounds root labels, never primary powers or $N$. [verify_four_networks.py](verify_four_networks.py)

```sh
python verify_four_networks.py
```
