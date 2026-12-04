# A capacity cut from exact orders of repeated-source outputs

Write F for the prime support of a unitary perfect N, and t_p=v_p(N). It is enough in this note to take p odd. For each p, each positive b|t_p with t_p/b odd gives the possible packet of order 2b. Keep b≥2, or also b=1 when p+1 has an odd divisor. Given any partial list E of these ordered pairs (p,b), let
$$
 C(q)=\#\{p:\text{some }(p,b)\in E\text{ has }2b\mid q-1\}.
$$
Count each eligible source only once in C(q). For q odd in F let L(q) be the sum of v_q(t_h) over all prime-power sources h in F that actually hit q, meaning q divides h^{t_h}+1. This includes the binary source if it hits q. Then
$$
 |E|\le \sum_{q\in F,\ q\mathrm{\ odd}}\min\{C(q),\ t_q-L(q)\}.
$$
One may replace L(q) by any certified lower bound. The cut can be restricted to q in any region containing all compatible targets, for example q≡1 mod d and q≥2B+1 if d|2b and b≥B throughout E. One can shrink C(q) further by testing actual orders: count p only if its unique index ord_q(p)/2 is an integer listed for p. Conversely the version above needs no primitive root computation.

Indeed Bang–Zsigmondy supplies a prime q of exact order ord_q(p)=2b; the exponent-6 exception is confined to base 2, and the sole excluded odd-base index at 2 is exactly the absent Mersenne case. In particular q|p^{t_p}+1, q is odd and q∈F. Select one witness for each (p,b). A fixed source p cannot use the same target twice since its order modulo that target is unique. Each used q therefore has at most C(q) selected witnesses. Moreover, for **every** source h hitting q, writing 2b'=ord_q(h) gives
$$
 v_q(h^{t_h}+1)=v_q(h^{b'}+1)+v_q(t_h/b')\ge1+v_q(t_h),
$$
by odd lifting and q∤b'. Thus the number of distinct sources hitting q is at most t_q−L(q), by exact odd capacity. Summation proves the cut. [Primitive-divisor theorem with its exceptions, Győry–Smyth, Theorem 13](https://www.maths.ed.ac.uk/~chris/papers/n_squared6.pdf)

For instance write t_p=2^j v with v odd. For fixed B with 1≤B≤v and fixed d|2^{j+1}, this row requires a target q≡1 mod d of size at least 2^{j+1}B+1 for **each** divisor b' of v with b'≥B and 2^j b'≥2. They are distinct within the row. Across rows the same q can be reused only up to the cut. The unrestricted consequence for each repeated odd p is that it must export to a prime q≡1 mod 2t_p, even if it avoids every prime in a fixed initial interval. If P is the largest prime dividing N then t_p≤(P−1)/2. In the fringe t_p>(P−1)/4, its only possible full-order target is the prime q=2t_p+1 and p must be a primitive root there. All repeated sources with that same exponent must share this target, with the exact capacity in the cut. This fringe condition is a consequence for actual solutions and does not bound P.

In the [approximate model](LOCAL_CAPACITY_LIMIT.md), every generic repeated exponent is divisible by q−1 for every q in the support. Its full-order packet has no admissible target. The cut detects the failure even for the integer example whose measured abundancy differs from two by less than one part in four billion. Up to any preassigned cutoff and at all on-support primes the local capacity inequalities of that approximate model nevertheless hold.

[Lean integer lemmas](PrimitiveRecipient.lean) sum the clipped recipient capacities and prove uniqueness of the fringe target given divisibility. The primitive-divisor and lifting theorems remain paper inputs. [Kernel replay](PRIMITIVE_LEAN_LOG.txt) · [Five-control subset enumeration](PRIMITIVE_CUT_LOG.txt).
