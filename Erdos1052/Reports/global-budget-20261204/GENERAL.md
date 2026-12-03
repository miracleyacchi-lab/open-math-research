# Branching, repeated exponents and dyadic slack for general unitary perfect numbers

Let \(N=2^a\prod_{q\in P}q^{e_q}\) be any unitary perfect number, \(P\) its set of odd prime factors, \(r=|P|\), and \(e_2=a\). Write \(x_p=p^{e_p}\) for a prime block and \(h_q=v_2(x_q+1)\). All unitary perfect numbers are even, and the defining equation is
\[
 \prod_{p\mid N}(x_p+1)=2N.
\]
Define two nonnegative integers
\[
 D=\sum_{q\in P}(e_q-1),\qquad
 \Delta=a+1-r=\sum_{q\in P}(h_q-1).
\]
The second equality is the valuation at 2. No assumption on the repeated primes or their exponents is imposed.

## Exact branching count

On the vertices \(\{2\}\cup P\), draw \(v_q(x_p+1)\) directed edges from \(p\) to \(q\) for each **odd** \(q\). The multiplicity matters even when two edges have the same endpoints. Put \(d_p=\sum_{q\in P}v_q(x_p+1)\), and let \(B=\sum_{p\mid N}\max(d_p-1,0)\). Then
\[
 \boxed{\quad B=D-1+t,\qquad
 \sum_{i=1}^t(\ell_i-1)\le\Delta,\quad}
\]
where \(t\) is the number of odd primes \(p\) with \(e_p=1\) and \(p=2^h-1\) for an integer \(h\ge2\), and \(\ell_i\) is the \(i\)-th prime.

Indeed the total indegree at each \(q\in P\) is \(e_q\), so \(\sum d_p=r+D\). A vertex with \(d_p=0\) must be odd with \(p^{e_p}+1=2^h\). If \(e_p\) is even the valuation is one, impossible. For odd \(e_p>1\) the integer \((p^{e_p}+1)/(p+1)\) is odd and greater than one. Hence \(e_p=1\) and \(p=2^h-1\), with \(h\) necessarily prime. Conversely every indicated block is terminal. Subtract one at each of the \(r+1\) vertices and restore the \(t\) zero-degree contributions to obtain \(B=D-1+t\). The \(t\) terminal exponents \(h\) are distinct primes contributing \(h-1\) apiece to \(\Delta\), which proves the inequality. For instance if \(\Delta=0\), then \(t=0\) and \(B=D-1\), so some odd prime must repeat.

## Classification when \(B=0\)

The complete list in this sector is \(6,60,90\). Equivalently, if the odd part of every \(p^{e_p}+1\), including the \(2\)-block, is \(1\) or a prime, these are the only possibilities. Counting a repeated odd factor as two occurrences is essential.

First every vertex is reachable from \(2\). Otherwise let \(S\) be the nonempty set of unreachable odd vertices. There are no incoming edges to \(S\) from its complement, so all \(q^{e_q}\) for \(q\in S\) are supplied internally. The ratio \(\prod_{q\in S}(1+1/x_q)\) would then be an integer strictly between one and two, impossible since the full product equals two and its \(2\)-factor is greater than one.

Under \(B=0\) there is at most one outgoing edge at every vertex and \(D+t=1\). The source has the unique successor \(F=2^a+1\), necessarily prime, so \(a\) is a power of two (including \(1\)). Reachability means the single path from \(2\) visits every vertex.

* If \(F\) occurs to exponent one and \(a=1\), the first vertex \(3\) is terminal and gives \(N=6\). For \(a\ge2\), \(F+1=2(2^{a-1}+1)\), so \(2^{a-1}+1\) is prime as well. The only positive consecutive powers of two are \(1,2\), forcing \(a=2\). The path starts \(2\to5\to3\). Exponent one at \(3\) terminates the path and gives \(60\). Otherwise \(D\le1\) forces \(e_3=2\), but \(3^2+1\) and \(2^2+1\) would both supply the singleton \(5\).
* Otherwise \(F=Q\) is the unique repeated odd prime, \(e_Q=2\), and \(t=0\). A singleton prime's odd successor is strictly smaller than the prime. Since the path cannot terminate, it must return to \(Q\), the only odd vertex from which an increase is possible. For \(a=1\), the path \(2\to3\to5\to3\) gives \(90\). For \(a\ge2\), \(v_2(Q^2-1)=a+1\). Its forced successive labels, conditional on their required primality, are
  \[
  Q_j=1+(Q^2-1)/2^j,\qquad 1\le j\le a.
  \]
  Indeed \(Q_1=(Q^2+1)/2\) and \(Q_j\equiv1\bmod4\) for \(j<a\), so the next singleton successor is \((Q_j+1)/2\). Throughout \(Q_j\ge Q_a=Q+2\). The odd part of \(Q_a+1=2^a+4\) is at most \((2^a+4)/4<Q\). If it is one, the path has a prohibited terminal. Otherwise the path has passed below \(Q\) and can never reach \(Q\) again. This contradiction finishes the classification.

Graham classified the full squarefree-odd-part sector \(D=0\) as \(6,60,87360\). The argument just given uses a different restriction, and handles the possible squared odd block directly. [Graham, *Unitary Perfect Numbers with Squarefree Odd Part* (1989)](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)

## Dyadic costs on many disjoint branches

For every nonempty \(S\subseteq P\), let \(A(S)\) denote the product of the target labels on all incoming crossing edges and \(O(S)\) the product on all outgoing crossing edges. Use multiplicities and empty products equal to one. Write \(H_S=\sum_{p\in S}h_p\). Exact cancellation gives
\[
 F(S):=\prod_{p\in S}(1+1/x_p)=2^{H_S}O(S)/A(S),\qquad
 A(S)>2^{H_S-1}O(S).
\]
The fraction on the right is in lowest terms: \(A\) has only odd prime factors inside \(S\) and \(O\) only odd primes outside. In particular, all multiplicities from repeated prime blocks are included in the entering supply.

Choose any directed spanning tree oriented out from \(2\), which exists by reachability. Exactly \(D\) edge occurrences lie outside it, since it has \(r\) tree edges and the full graph has \(r+D\) edges. Each extra edge has a target \(q\) with \(e_q\ge2\), since the tree already supplies one occurrence there. Set \(b=\#\{q\in P:e_q\ge2\}\).

Take any antichain of odd tree vertices, meaning that no selected vertex lies on the route from \(2\) to another. Their descendant sets \(S_v\), including each \(v\), are disjoint. Call a set unaffected if no extra edge crosses its boundary. There are at most \(D+b\) affected sets: an outgoing extra edge can contaminate at most one set at its source, and the targets of all extra edges can belong to at most \(b\) sets. For an unaffected set \(A(S_v)=v\) and \(O(S_v)=1\), hence
\[
 H_{S_v}=\lceil\log_2 v\rceil,\qquad
 \lceil\log_2 v\rceil-\log_2 v=\log_2 F(S_v).
\]
The sum of these differences over all unaffected sets is strictly less than one, by disjointness and \(F(P)<2\). Consequently for every \(0<\eta\le1\), the number of antichain labels whose upward gap to the next power of two is at least \(\eta\) in base-two logarithms is strictly less than
\[
 D+b+1/\eta.
\]
This is a restriction on simultaneous branches, including in graphs with arbitrary repeated factors. It leaves unbounded chains and labels approaching powers of two. It gives no absolute upper bound on \(D\), \(r\), or \(N\).

## Checks on the five known examples

The columns below were computed from the integer factorizations. In an additional check every nonempty subset of the odd supports was tested by exact rational arithmetic for the crossing identity, its reduced denominator, and \(1<F(S)<2\).

| \(N\) | \(a\) | \(r\) | \(D\) | \(\Delta\) | \(B\) | \(t\) | subsets checked |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 1 | 1 | 0 | 1 | 0 | 1 | 1 |
| 60 | 2 | 2 | 0 | 1 | 0 | 1 | 3 |
| 90 | 1 | 2 | 1 | 0 | 0 | 0 | 3 |
| 87360 | 6 | 4 | 0 | 3 | 1 | 2 | 15 |
| 146361946186458562560000 | 18 | 11 | 3 | 8 | 4 | 2 | 2047 |

The cut and degree arguments are elementary and entirely separate from the odd-\(e\) FiveSupport hypotheses. These results have mathematical proofs and finite checks here; no Lean verification of this file is asserted. [Subbarao and Warren, *Unitary Perfect Numbers*, definitions and evenness](https://doi.org/10.4153/CMB-1966-018-4)
