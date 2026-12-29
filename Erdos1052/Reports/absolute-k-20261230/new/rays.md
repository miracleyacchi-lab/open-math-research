# A compactness reduction for a bounded number of nonfree rows and large valuations

Use the notation of [the path lemma](paths.md). In particular $W=K-\Omega(2^a+1)$ counts surplus prime factors from odd components, and $o(z)$ denotes the odd part of a positive integer.

## Proposition

Fix nonnegative integers $A,B$ and an integer $h\ge2$. Suppose infinitely many distinct unitary perfect numbers satisfy both bounds
$$
 D=\#\{q\in P:x_q+1\ne 2p\text{ for every odd prime }p\}\le A,\qquad
 B_h=\#\{q\in P:e_q\ge2,\ v_2(q+1)>h\}\le B.
$$
For $h=2$ the second count is precisely the number of repeated odd bases $q\equiv7\pmod8$. A bound on $W$ suffices for these assumptions because $D\le W+1$ and $B_2\le2W$ by the path lemma. Indeed, every prime counted by $B_2$ has odd order of 2 and cannot divide $Y$.

Then there is a positive rational $C$ and a finite, nonempty family of infinite sequences, indexed by $i=1,\ldots,s$ with $s\le A$, satisfying
$$
 2=C\prod_{i=1}^s\prod_{j\ge1}
      \frac{2^{k_{ij}}q_{i,j+1}}{q_{ij}^{e_{ij}}}.
$$
All $q_{ij}$ are mutually distinct odd primes at least 5, $e_{ij}=2^{d_{ij}}$ with $d_{ij}\ge1$, and $k_{ij}\ge1$ are integers. Every sequence satisfies
$$
q_{i,j+1}=1+\frac{q_{ij}^{e_{ij}}-1}{2^{k_{ij}}}.
$$
All intermediate numbers $1+(q_{ij}^{e_{ij}}-1)/2^\ell$ for $1\le\ell\le k_{ij}$ are primes. Also $v_2(q_{ij}+1)\le h$. If $W$ is itself bounded, the rays can additionally be chosen so each finite collection of the $q_{ij}$ divides a common $2^a+1$ for infinitely many indices in the original family. On each sequence, omitting the first subscript and putting $D_j=\sum_{m<j}d_m$, there is a constant $c>0$ such that
$$
\log_2 q_j\ge c\,2^{D_j},\qquad
\sum_{m<j}k_m\le v_2(q_1-1)+hD_j.
$$
In fact at least two sequences are necessary.

### 1. Uniform summability

In each finite solution use the graph of free arcs $q\to p$ when $x_q=q^{e_q}=2p-1$. As proved in the path lemma, it has at most $A$ finite paths. Each cycle has a repeated base, since an ordinary arc from $q$ goes to a smaller prime. Put $u(q)=o(q-1)$.

Along a path, $u$ stays fixed or increases by a factor at least 3. On a cycle it is constant. At any fixed $u$ the distinct bases have the form $1+2^t u$, $t\ge1$. At most two of them on a given path or cycle can be repeated. To see this, a free repeated base preserving $u$ must have $e=2^d$ and $o((q^e-1)/(q-1))=1$. If $d\ge2$ the factor $(q^2+1)/2$ precludes this. If $d=1$ then $q+1$ is a power of 2, hence $q=2u+1$. This allows only one such repeat. The last base at this value of $u$ can instead increase $u$ or terminate the path. Each cycle therefore uses a repeated prime of the form $2^t-1$, $t\ge2$. At most $h-1$ such bases have $t\le h$, and at most $B$ have $t>h$. This bounds the cycle count by $B+h-1$.

For real $T\ge2$, at fixed $u\le T$ the ordinary components $q>T$ contribute at most $2/(T-1)$ to the sum of reciprocals by a geometric series in $2^{-t}$. The repeated components $x_q>T$ contribute at most $2/T$. There are at most $1+\log_3 T$ such values of $u$ per path or cycle. For the remaining values $u>T$, the entire contribution at a given $u$ is at most $\sum_{t\ge1}1/(2^t u)=1/u$. Consequently
$$
 \sum_{x_q>T}\frac1{x_q}
 \le(A+B+h-1)\left[(1+\log_3 T)
    \left(\frac{2}{T-1}+\frac2T\right)+\frac{3}{2T}\right].
$$
This tends to zero uniformly. It also bounds the logarithm of the corresponding product of $1+1/x_q$.

### 2. Stabilization

Take a sequence of pairwise distinct solutions. For each fixed odd prime power $x$, pass by diagonal selection to a subsequence on which the truth of “$x$ is a full component” eventually stabilizes. Also stabilize “$q\mid Y$” for each fixed odd prime $q$, and the value of $a$ in the sense that it is either constant or tends to infinity. Call a component stable if it eventually occurs. Different stable components have different bases.

There must be infinitely many stable components. Indeed, uniform summability permits passage to the limit in
$$
2=(1+2^{-a})\prod_{q\in P}(1+1/x_q).
$$
If the stable set were finite, all its members would simultaneously occur in every sufficiently late solution. For $a\to\infty$ their product would equal 2 already, whereas the binary factor is strictly greater than 1. For constant $a$ the stable components and the binary factor would already give equality, leaving no further component and contradicting distinctness. Thus the stable set is infinite. This also forces $a\to\infty$, since $|P|\le a+1$ by the 2-adic valuation. We have
$$
 2=\prod_{x\text{ stable}}(1+1/x).
$$

### 3. Structure of the stable graph

Retain free arcs only between stable components. A stable vertex of base $p$ has at most one possible predecessor, the component $2p-1$. Therefore every stable vertex with no stable predecessor is eventually an actual start. There are at most $A$ such vertices by simultaneous occurrence of any finite list. Likewise there are at most $B+h-1$ stable cycles.

No vertex admits an infinite backward path of distinct vertices. The positive integers $u$ are nonincreasing backwards, hence eventually constant. As in Section 1, at most one free repeat preserving a fixed $u$ can occur. Thus an infinite backward path would eventually consist entirely of ordinary primes. Starting at a prime $p$ in this segment, its successive predecessor bases would be $1+2^\ell(p-1)$ for every $\ell\ge1$. At $\ell=p-1$ this is a multiple of $p$ larger than $p$, a contradiction.

Consequently the stable graph consists of finitely many cycles, finite paths and infinite forward paths. A stable free row may point to a base with exponent tending to infinity. In that case its stable path ends there. The argument uses no assumption of forward closure. At least one infinite forward path exists, since there are infinitely many stable components.

Every infinite forward path has infinitely many repeated bases since ordinary arcs strictly decrease the base. By simultaneous occurrence at most $B$ stable repeated bases have $v_2(q+1)>h$. If also $W\le W_0$, at most $2W_0$ stable repeated bases are eventually outside $Y$ by the finite odd-part balance and simultaneous stabilization. Discard a finite initial segment of each infinite path, starting the remaining ray at a repeated base, so all remaining repeated bases are greater than $2^h$ and satisfy $v_2(q+1)\le h$, and in the bounded-$W$ case eventually divide $Y$. All discarded components and all finite paths and cycles contribute a finite rational factor $C$.

### 4. Compression and growth

On each remaining ray list consecutive repeated bases $q_j$, with exponents $e_j=2^{d_j}$ by freeness. Let $k_j$ count the arcs from $q_j$ to $q_{j+1}$. All intermediate bases are ordinary primes. The successive bases after $q_j$ are $1+(q_j^{e_j}-1)/2^\ell$ for $1\le\ell\le k_j$. Multiplication of the abundance factors from the row of $q_j$ up to, and excluding, the row of $q_{j+1}$ cancels all intermediate bases and gives
$$
 \frac{2^{k_j}q_{j+1}}{q_j^{e_j}}
   =1+\frac{2^{k_j}-1}{q_j^{e_j}}.
$$
This proves the asserted product, with absolutely convergent logarithms by Section 1.

As in the path lemma, $u(q_{j+1})=o(q_j^{e_j}-1)$. In its factorization $o(q_j+1)\ge3$ because $q_j>2^h$ and $v_2(q_j+1)\le h$. Also $o(q_j+1)\ge u(q_j)/2^{h-1}$. The remaining factors $(q_j^{2^\ell}+1)/2$ are at least $u(q_j)^{2^\ell}$ for $1\le\ell<d_j$. Consequently
$$
 u(q_{j+1})\ge3u(q_j),\qquad
 u(q_{j+1})\ge 2^{1-h} u(q_j)^{e_j},\qquad
 \frac{u(q_{j+1})}{2^h}\ge\left(\frac{u(q_j)}{2^h}\right)^{e_j}.
$$
We may discard a further finite initial segment to have $u(q_1)>2^h$. Then $c=\log_2(u(q_1)/2^h)>0$ works. Writing $t_j=v_2(q_j-1)$ and using $v_2(q_j+1)\le h$, the factorization of $q_j^{2^{d_j}}-1$ gives
$$
 t_{j+1}=t_j+v_2(q_j+1)+d_j-1-k_j
         \le t_j+hd_j-k_j .
$$
Summing gives the claimed upper bound on the total lengths.

### 5. Exclusion of a single infinite ray

Write $q=q_j$ for the first omitted repeated base in this one ray, and $H=\sum_{m<j}k_m$. For $C=E/F$ in positive integers the partial product is
$$
 P_j=\frac{E2^H q}{F q_1\prod_{m<j}q_m^{e_m-1}}.
$$
Its displayed denominator is $E2^H q/P_j=O(2^H q)$. Since $P_j<2$ we get $2-P_j\gg 1/(2^H q)$. The growth bounds imply $2^H=O((\log q)^h)$ and likewise $2^{t_j}=O((\log q)^h)$.

The first omitted component is $q^{e_j}\ge q^2$. All subsequent bases are at least $u(q_{j+1})$, which by the first free arc from $q$ and the monotonicity along intermediate arcs satisfies
$$
 u(q_{j+1})\ge u(q)o(q+1)\ge \frac{q^2-1}{2^{h+t_j}}.
$$
Thus every omitted component exceeds $T=c' q^2/(\log q)^h$ for a fixed sufficiently small $c'>0$ and all sufficiently large $j$. The uniform tail estimate applies to the stable graph by finite simultaneous occurrence. It yields $2-P_j=O((\log q)^{h+1}/q^2)$, contradicting the lower bound. This proves the proposition. $\square$

**Scope.** This reduction leaves the possibility of two or more rays whose combined product is rational. The reduction requires the two bounded counts in the proposition.
