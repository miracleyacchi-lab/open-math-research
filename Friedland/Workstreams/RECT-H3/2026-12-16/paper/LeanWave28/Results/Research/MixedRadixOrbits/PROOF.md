# Mixed-radix character cuts for short and narrow-upper H3

This packet gives a mathematical reduction and exact finite-field replays.
It does not assert that the replays or the subsequent rank-to-GridSpan
specializations have already been checked by Lean. In particular, none
of these results removes a key from a Lean-verified residual roster.

## M: simultaneous specialization of approximate-equal-size buckets

Let (D=a+b+c-2), and let (K) divide the requested critical rank
(R=sK). For the (a,b,c) factor bases, use weights
(i, a j, abk) modulo (K). The weight (h) tensor-coordinate subspace
has a basis indexed by those ((i,j,k)) with
(i+aj+abkequiv hmod K). This integer mixed-radix expression enumerates
(0,ldots,abc-1) bijectively, so the (K) bucket sizes differ by at
most one, for arbitrary positive (a,b,c,K). In particular, each has
size at most (sD) if (RDge abc). This is only a capacity observation,
not a sufficient rank argument.

Use (s) rank-one points with independent factor-coordinate parameters.
For each character (h), form the projection (T_h) of their true
tangent derivative map to that character's subspace. Its entries are
integer-coefficient polynomials. A successful prime-field rank test
at a possibly different parameter tuple for each (h) proves that
one full-size minor (Delta_h) of (T_h) is not identically zero over
(mathbb C): its reduction modulo the tested prime was nonzero at
that tuple. The product (prod_hDelta_h) is then a nonzero polynomial
over (mathbb C), so there is one common parameter tuple at which
every projection has full rank. There is no assumption that independently
chosen binary matrices themselves agree.

Choose a complex primitive (K)-th root of unity and let (g) multiply
the factor basis coordinates by the corresponding powers. Take all
(K) orbit labels of each of the (s) points. The span of the (R=sK)
actual orbit tangent spaces contains each character projection of
each original tangent vector, since the Fourier projector
(K^{-1}sum_{t=0}^{K-1}omega^{-ht}g^t) is a linear combination of
vectors in those tangent spaces. Consequently the full tangent space
is spanned. The established bounded grid lemma converts an actual
complex witness into the required finite integer-grid witness with
(2abc+1) allowed coordinate values and the correct quantifier order.

No primitive (K)-th root is needed in the field used to test the
determinants. In particular GF(2) is valid even for odd (K); the
character geometry and simultaneous specialization take place over
(mathbb C). Allowing different binary specialization seeds for
each minor makes several small packed-inverse routes possible.

## C: positive exact test scopes

| (a,b,c;R) | K | Field | Verification |
|---|---:|---:|---|
| (10,31,38;153) | 17 | 103 | all 17 blocks, common seed 2 |
| (10,71,73;341) | 31 | 311 | all 31 blocks, common seed 1 |
| (10,92,97;453) | 151 | 907 | all 151 blocks, common seed 1 |
| (12,23,25;119) | 17 | 103 | all 17 blocks, common seed 1 |
| (21,21,235;377) | 29 | 59 | all 29 blocks, common seed 1 |

For the first, second and fourth rows, independent binary tests also
give the full respective 17, 31 and 17 blocks. Every binary log line
identifies the fixed character, observed rank and number of rows,
an exact unsigned 64-bit seed, and the first successful attempt.
The prime-field program uses no floating-point arithmetic. Its
literal matrix is the transpose of the projected derivative map,
obtained by placing the three products (y_jz_k,x_iz_k,x_iy_j) in
the actual three direction slots of every label and coordinate.

The successful finite replays do not prove a general arbitrary-format
rank assertion. The general weight balancing alone would not imply
such an assertion, and attempts with very few prototype labels can
be rank deficient. Formal rank-lifting and kernel checks are tracked
separately.
