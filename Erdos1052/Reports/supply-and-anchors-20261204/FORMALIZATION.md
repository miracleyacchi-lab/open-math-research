# Effective anchor localization over the natural numbers

Let a unitary perfect number have binary block $2^a$. An odd prime base $b$ is an anchor if its exponent exceeds one or $(b+1)/2$ is not an odd prime. The support decomposes into paths of labels $1+2^j(b-1)$. [Anchor decomposition](../global-budget-20261204/ANCHORS.md)

## Uniform separation of a prefix from two

Define

$$
 G(0)=1,\qquad G(k+1)=2G(k)+(4G(k))^{k+1}.
$$

For positive denominators $n_1\le\cdots\le n_k$, put $P=\prod_i(n_i+1)$ and $D=\prod_i n_i$. If $P<2D$, then

$$
                 D\le G(k)(2D-P).
$$

This allows every positive denominator, including even or repeated denominators. Let a prefix have mass $P/D$ and gap $g=2D-P$. Adjoin the denominator $n$ and put $h=2Dn-P(n+1)>0$. Then $P+h=gn$. When $n\ge4G(k)$, induction gives $2P\le4D\le4G(k)g\le gn$. Hence $gn\le2h$ and $Dn\le2G(k)h$. When $n<4G(k)$, sorting bounds the new denominator product by $(4G(k))^{k+1}$, and $h$ is a positive integer. [AnchorLocalization.lean](AnchorLocalization.lean)

## Local and global bounds

The reciprocal deficit of a factor $U/V\ge1$ is $1-V/U$. If each of $s$ factors satisfies $T(U_i-V_i)\le U_i$, the product satisfies

$$
       T\prod_i U_i \ \le\ T\prod_i V_i+s\prod_i U_i.
$$

If those factors complete a prefix $P/D$ to the exact product two, the reciprocal deficit of the entire tail equals $(2D-P)/(2D)$. The preceding gap forces $T\le2sG(k)$.

For a path of length $L$ rooted at $b$ with exponent $t$, set $X=b^t$ and $Z=2^L$. Its telescoped numerator and denominator are $U=(X+1)Zb$ and $V=X(1+Z(b-1))$. The verified bound $(b+1)(U-V)\le2U$ uses $X\ge b$ and $b\ge1$. The binary factor has reciprocal deficit $1/(2^a+1)$. Take

$$
     T(s,k)=2(s+1)G(k)+1.
$$

At a cut with $k$ covered odd blocks and $s$ unvisited anchors, either $2^a+1<T(s,k)$, or some remaining anchor satisfies $b+1<2T(s,k)$. This holds at $s=0$, when the binary factor is the entire tail.

For $m$ total anchors define $R_0=0$, $R_{j+1}=R_j+2T(m,R_j)$. The theorem **effectiveAnchorBound** proves

$$
                2^a+1<T(m,R_m)
$$

from the exact cut products, nondecreasing anchor order and the bound that the next path contributes at most $b$ vertices. The computed bound depends only on $m$. The auxiliary theorem **rayLengthAtReturn** proves that a ray of prime labels stops before index $k>0$ whenever $2^k\equiv1\pmod b$. Fermat's little theorem supplies the return $k=b-1$. [AnchorLocalization.lean](AnchorLocalization.lean)

A formal statement starting from the definition of a unitary perfect integer still requires constructing the sorted primary powers and products at each cut, proving the finite path partition, invoking Fermat's congruence for the odd prime base, and identifying the cut products with the unitary-divisor identity. The earlier anchor report proves the finiteness of candidate numbers once $a$ is bounded. [Anchor proof](../global-budget-20261204/ANCHORS.md)

## Counting multiple suppliers

For a finite matrix of ordinary supply multiplicities, let $c_j$ be total incoming multiplicity including source occurrences and $d_i$ total outgoing multiplicity. Assume each $c_j\ge1$, exactly one designated terminal has $d_z=0$, and $d_i\ge1$ for every other vertex. If $R$ is the total external supply, then

$$
         1+\sum_j(c_j-1)=R+\sum_i\max(d_i-1,0).
$$

Double-counting the entire internal edge matrix includes repeated entries. The position of the terminal in the enumeration is arbitrary. In particular $R\le1+\sum_j(c_j-1)$. The identity applies to the ancestors of a terminal once the closed incoming edges and internal nonterminal successors have been identified. [SupplierCount.lean](SupplierCount.lean)

Both modules use the pinned Lean 4.33.1 standard library. The logs record the reported axiom dependencies and separate kernel replay of the compiled objects. [Anchor log](ANCHOR_LEAN_LOG.txt) · [Supplier log](SUPPLIER_LEAN_LOG.txt)

## Verification of the eight modules in this report

The [fresh kernel replay](KERNEL_REPLAY.txt) records a build and a separate leanchecker pass for each of the eight modules with Lean 4.33.1. [EndpointCofactor](EndpointCofactor.lean) proves the two lower bounds on the multiple of the charge modulus from its residue modulo 12 and the two possible residues of the complementary product modulo 25. The order and quadratic reciprocity argument supplying its inputs is given in [the endpoint proof](TIP_RESIDUE.md).
