# Exact Fourier coordinate change (Cycles §2)

The formulas are about actual offsets once the physical quotient chart has
been produced. This packet does **not** claim the physical conic charts
exist, the homogeneous cycle system has only zero, the columns are
independent, or stationary H3 is established.

1. **StationaryFourierTransform129**: over a field, the character table is
   literally a Vandermonde matrix on the distinct nodes \(r^j\). Its
   synthesis is bijective, both in one axis and in two axes. Primitive
   complex roots are supplied for each positive length. Multiplication
   by \(r^j\) moves one frequency, exactly by the cyclic wrap including
   length one. The product \(\xi^\alpha\zeta^j\) moves both frequencies:
   its coefficients read \(h_{k-1,i-1}\).
2. **StationaryFourierReduction129**: literal base pivot
   \(1-u\zeta^j\xi^\alpha\) gives \(h_{ki}=u h_{k-1,i-1}+z_{ki}\),
   equivalently. When the entries of the declared pivot are nonzero,
   its map is bijective. The row-coordinate last equation is exactly
   \(v_{ki}=h_{ki}-w_k z_{ki}\), and the flags are exactly
   \(z_{ki}=0\) for \(k\notin I\), \(v_{ki}=0\) for \(i\notin D\).
   The values of \(w_k\) outside \(I\) do not matter.
3. **StationaryFourierPhysical129**: the terminal radial data may be
   specified in the original first-coordinate basis, not assumed
   independent in a new chart. Commuting the finite sums and applying
   both bijections gives the same D-support statement. The last equation
   can likewise be written on the original first-coordinate basis.
   Separate nonzero column factors \(\beta_j\) can be normalized
   independently. The physical-chart iff now exposes the exact input
   to a separate cyclic eliminator.

The dependence on the primitive root is only through its period and
the distinct nodes. All implications connect genuine equalities over
a field; there are no numerical root samples, arbitrary matrix-rank
hypotheses, or extra axioms.
