# Mesh excess across a growing set of small primes

In the [contiguous-support mesh](MESH_CAPACITIES.md), the ordinary local excess is concentrated, to first order, at polynomially small prime labels. For every fixed real \(\theta>0\), uniformly in the allowed exponent assignments, one has
\[
 \sum_{3\le r\le B^\theta}E_r
     =\pi(B)\log\log B+O_\theta(\pi(B)),
 \qquad
 \sum_{r\text{ odd prime}} E_r
     =\pi(B)\log\log B+O(\pi(B)).                              \tag{1}
\]
The sums are over primes, and outside the support the target exponent is zero. In terms of rank both sums are \((1+o(1))m\log\log m\). For \(0<\theta<1/2\), almost every prime \(r\in[B^\theta,2B^\theta]\) also receives \(\gg B/(r\log B)\) **distinct singleton** supplies. These are properties of the mesh and do not invoke any unproved distribution statement for an actual unitary-perfect support.

**Total.** Choose a fixed \(0<\eta<\min(\theta,1/2)\), and first count the sources \(p+1\) at all odd primes \(p\le B\). By Bombieri–Vinogradov in its prime-counting form, the contribution of the first powers of the odd primes \(r\le B^\eta\) is
\[
 \sum_{3\le r\le B^\eta}\pi(B;r,-1)
   =\operatorname{Li}(B)\sum_{3\le r\le B^\eta}(r-1)^{-1}
      +O_{A,\eta}(B/(\log B)^A)
   =\pi(B)\{\log\log B+O_\eta(1)\}.
\]
Primes indexed by \(p=2\) affect this formula by at most one. The second step uses the prime harmonic sum, the convergent correction \(\sum_r(1/(r-1)-1/r)\), and the quantitative PNT. This lower bound already gives the leading term. Additional factors with base prime \(r>B^\eta\), counting multiplicity, cost at most \(\log(B+1)/(\eta\log B)\) per odd source. Higher layers \(r^j\) with \(j\ge2\) and \(r^j\le B^\eta\) cost \(O(\pi(B))\) in total by Bombieri–Vinogradov again: all prime-power moduli are distinct and \(\sum_{r,j\ge2}1/\varphi(r^j)\) is finite. For the remaining higher layers, upper bound them by \(\sum_{B^\eta<r^j\le B+1,\ j\ge2}(B/r^j+1)\). There are \(O(\sqrt z\log(2z))\) powers with exponent at least two up to \(z\), so summation in dyadic ranges bounds this contribution by \(O_\eta(B^{1-\eta/2}\log B+\sqrt B\log B)=o(\pi(B))\). [Bombieri–Vinogradov for prime counts, Chapter 26](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=288)

Replacing the small powers in this estimate costs \(O(\sqrt B)\) over all odd targets: each old or new integer is \(\le2B+1\) and has \(O(\log B)\) prime factors with multiplicity, and there are \(O(\sqrt B/\log B)\) such labels. The binary cost is \(O(\pi(B))\). Indeed the proof of the fixed-prime progression estimate in [MESH_CAPACITIES](MESH_CAPACITIES.md) applies to the singleton shift for \(r=2\) as well, with \(\sum_{j\ge1}1/\varphi(2^j)=2\); thus \(a=(2+o(1))\pi(B)\). The binary source has at most \(\log(2^a+1)/\log3\) odd prime factors counting multiplicity. Finally \(\sum_{r>2}t_r=O(\pi(B))\): the large primes are singletons and the small powers cost at most \(O(\sqrt B)\) extra. Passing from aggregate incoming counts to the sum of positive excesses differs by at most this total demand. These estimates sandwich both quantities in (1).

**Distinct suppliers.** Put \(Y=B^\theta\) for fixed \(0<\theta<1/2\). For every \(r\in[Y,2Y]\) the expected count in the interval \(B/2<p\le B\) with \(p\equiv-1\bmod r\) is \((\operatorname{Li}(B)-\operatorname{Li}(B/2))/(r-1)\gg B/(Y\log B)\). These labels are all genuine singletons when \(B>8\). Applying Bombieri–Vinogradov at \(B\) and at \(B/2\) shows that the number of \(r\)'s whose count is below half its main term is \(O_{A,\theta}(Y/(\log B)^A)\) for any fixed \(A>0\). The exponent in the error theorem may be chosen larger than \(A+1\). In particular infinitely many new distinct recipient primes must oversupply in this model as the cutoff grows. Counting these suppliers does not require any information about \(2^a+1\).

[Finite controls](verify_mesh_layers.py) reconstruct the singleton-tail lower bound at \(r\le\lfloor B^{1/3}\rfloor\) for three cutoffs, independently check the exact incoming total on the baseline assignments, and test all five known zero-excess controls. At \(B=10^6\), every one of the 24 odd primes up to 100 oversupplies already from singleton labels above \(\sqrt{2B}\). Their combined excess is at least 152,417 from that tail alone and equals 152,738 on the full basic mesh.
