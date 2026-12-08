# Exact simultaneous-column theorem for the eleven-slice paired receiver

2026-12-08 JST. This is a uniform characteristic-zero linear-algebra
statement for the actual geometric paired family. It does not yet prove
the global allocation step or a full beyond-reserve Friedland theorem.
No geometric Lean verification is claimed.

## 1. Exact theorem

Use eleven nodes `t_i=2^i`, i=1,...,11. The five rows of X have ones on
consecutive triples `(2j+1,2j+2,2j+3)`, j=0,...,4. Put D=diag(t_i) and
W=ker X, of dimension six. Use the inherited kernel vectors

    v_(2j+1)=2^(-j),    v_(2j+2)=-3*2^(-j-1),
    w_(2j+1)=2^(-2j),   w_(2j+2)=-5*2^(-2j-2).

For an integer L>=16 set

    C_L=[v,D^L v,D^3 w,D^2 w], V=C^11/im C_L, pi:C^11->V.

The saved four-row determinant proves rank C_L=4, so dim V=7. These
are the actual quotient generators in the nonzero-tail paired nu3
reduction, with the same global exponent L in every block.

Consider any at most seven distinct cells `(i,n)` with integer
`n>=L+2`. Cells sharing a first index i necessarily have distinct
exponents. Assign one freely chosen alpha_i in W to each first index.

**Theorem.** The columns `pi D^n alpha_i` can be made independent,
except in precisely the following impossible case: there are seven
cells and all seven exponents are equal. In that case their images lie
in a six-dimensional subspace. The theorem allows exponents to coincide
between different first indices and includes all patterns of repeated
first indices.

L>=16 is a simple sufficient threshold for the displayed support-minor
proof. An actual embedding also requires the global tensor first axis
to contain these eleven slices and have its own exponent L=(a+1)/2;
no claim identifies an abstract eleven-slice block with a smaller global
format.

## 2. Each monomial image is a distinct hyperplane

Write `M_n:W->V, alpha->pi D^n alpha`. The inherited calculation of
`XD^(-n) C_L` applies to five rows as well as the older 2/3/4-row blocks.
It is a five-by-four Vandermonde matrix with nonzero column factors for
n>=L+2. Its four bases, after extracting `lambda=2^(-2n)`, are

    beta=(1/2, 2^(2L-1), 16, 4).

They are distinct. Consequently its rank is four, M_n is injective,
and `H_n=M_n(W)` is a hyperplane of V.

There is an explicit normal proving all these hyperplanes are distinct.
Let `P(x)=product_j(x-beta_j)=sum_(j=0)^4 c_j x^j`. The left kernel
of the five-by-four Vandermonde matrix has entries
`lambda^(4-j)c_j`. Therefore a normal to H_n, considered in the dual
annihilator of im C_L, is `D^(-n) X^T (lambda^(4-j)c_j)_j`.
Multiply it by `2^(10n)` and put q=2^n. Its coordinates are

    y_n(2j+2)=c_j,                        0<=j<=4;
    y_n(2j+1)=q c_j+q^(-1)c_(j-1),        0<=j<=5,                (1)

where c_-1=c_5=0. The last even coordinate is c_4=1, which fixes the
projective scale. The first odd coordinate is q c_0, and c_0 is nonzero.
Thus H_n=H_m forces q=2^m and hence n=m. Equation (1) is also checked
as a symbolic identity with independent variables q=2^n and z=2^L.

For seven cells with seven different first indices, this proves the
theorem immediately. If not all exponents are equal, choose a last
hyperplane H and an earlier, different hyperplane H'. Choose one vector
from H' outside H and extend to six independent vectors, each in its
prescribed six-dimensional hyperplane; at each extension the preceding
span has dimension at most five. Their span differs from H, so the last
vector can be chosen in H outside it. The source vectors exist because
M_n is an isomorphism from W to H_n.

## 3. Repeated groups by disjoint supports

If a coordinate set S has a complementary four-row nonzero minor of C_L,
then pi is injective on its coordinate subspace. Let alpha in W have
nonzero entries on all of a support S. For r distinct exponents and
r<=|S|, the columns `D^n alpha` are independent on S. This is the
ordinary generalized Vandermonde theorem at distinct positive nodes:
a nonzero combination of r distinct real powers has at most r-1 positive
zeros, by division by the smallest power followed by induction using
Rolle's theorem.

Consequently disjoint supports with total size at most seven and a
nonzero complementary C_L minor prove simultaneous independence for
the corresponding repeated groups, even when exponents in different
groups coincide.

One repeated group of at most six columns uses all six odd coordinates,
with alternating coefficients `(1,-1,1,-1,1,-1)`. For seven columns use
support `(1,3,5,7,9,10,11)` with values `(1,-1,1,-1,1,1,-2)`.
Both vectors lie in W. The complement includes rows `(2,4,6,8)`, whose
inherited determinant, with z=2^L, is

    -292950 z^2(z-1)(z+1)(z^2-32)(z^2-8),                         (2)

nonzero in the stated range.

All multi-repeated cases are in the following table. On each listed
support use alternating coefficients starting with +1. The support
size may exceed its group size, as for the third pair in `(2,2,2)`;
that is allowed by the rectangular Vandermonde rank argument.

| Repeated group sizes | Disjoint supports | Complementary four rows |
|---|---|---|
|2,2|`(1,2); (10,11)`|`(3,4,5,6)`|
|3,2|`(1,3,4); (10,11)`|`(2,5,6,7)`|
|4,2|`(1,3,5,6); (10,11)`|`(2,4,7,8)`|
|3,3|`(1,3,4); (6,7,8)`|`(2,5,9,10)`|
|2,2,2|`(1,2); (10,11); (4,5,6)`|`(3,7,8,9)`|
|5,2|`(1,3,5,7,8); (10,11)`|`(2,4,6,9)`|
|4,3|`(1,3,5,6); (8,9,10)`|`(2,4,7,11)`|
|3,2,2|`(4,5,6); (1,2); (10,11)`|`(3,7,8,9)`|

Each vector is visibly a path relation among the columns of X; the
exact script also multiplies it by X. In table order the determinant
polynomials are

    107520z^3 -198912z^4 +100800z^5 -9408z^6;
    1204224z^2 -1918560z^5 +826896z^6 -112560z^7;
    -43223040z^2 +46670400z^4 -4003650z^7 +556290z^8;
    980582400z^2 -1005244800z^5 +28842450z^9 -4180050z^10;
    -12845056z^3 +20817664z^7 -9249408z^8 +1276800z^9;
    -142410240z^2 +162242640z^4 -19930050z^6 +97650z^9;
    2140185600z^2 -2249241120z^4 +109148235z^7 -92715z^11;
    -12845056z^3 +20817664z^7 -9249408z^8 +1276800z^9.              (3)

All are nonzero for every z>=2^16. To verify this uniformly, divide the
sum of absolute values of all lower coefficients by the absolute leading
coefficient. The eight exact ratios are

    303/7, 2351/67, 149043/883, 1918733/3981,
    47893/1425, 515211/155, 42843571/883, 47893/1425.

Their maximum is less than 2^16. For z>=1, the lower terms have absolute
sum at most that ratio times the leading coefficient magnitude times
z^(degree-1). Thus the leading term strictly dominates for all stated z.
This argument proves nonvanishing for every integer L>=16, not just
for sampled L values.

## 4. Adding singleton groups without losing independence

Suppose some first indices repeat. Remove all singleton groups for the
moment. The one-group construction or one of the eight table rows makes
the repeated columns independent. This is a nonempty Zariski open in the
product of their source spaces W.

For every exponent n attached to a singleton group, require in addition
that the span R of the repeated columns is not contained in H_n. This
is another nonempty open. Indeed a repeated group has at least two
distinct exponents, so one of them m differs from n; the image M_m(W)
is H_m, which is not contained in H_n by Section 2. A source choice can
make that one repeated column lie outside H_n. The parameter product
is irreducible, so these finitely many nonempty opens intersect.

Fix sources in their intersection. If the repeated span has dimension r,
then for every singleton H_n its image in V/R has dimension

    dim H_n - dim(H_n intersect R) = 6-(r-1)=7-r.

Thus every singleton source can supply an arbitrary vector of V/R.
Choose them successively independent. This completes every partition
of seven with at least one repeated group. The eight table patterns
are exactly the possibilities with two or more repeated groups after
singletons are removed; the script enumerates the 15 integer partitions
of seven to verify this finite combinatorial coverage.

For fewer than seven cells, add dummy cells at new first indices to
reach seven, using a different exponent if necessary. The resulting
seven-cell pattern is allowed and not the exceptional all-equal pattern.
Its independent columns restrict to independent original columns.

If seven exponents are equal, distinct cells force all seven first
indices to differ, and all images lie in H_n of dimension six. This
proves both necessity of the stated exception and sufficiency in all
other cases.

## 5. What this does and does not complete

This is an actual local receiver theorem with arbitrary integer exponents
in its valid range and all first-index repetition patterns. It explains
precisely how the eleven-slice receiver differs from the nine-slice one:
its seven output coordinates cannot all be used by one monomial.

A global construction must still distribute projection labels among
blocks and prove a nonzero joint determinant using actual shared long
factors. A combinatorially feasible assignment, or local minors proved
separately, is not yet that determinant proof. In particular the old
unrestricted greedy node-scaling argument may allocate seven identical
exponents to one eleven-slice block, producing a zero local factor.
No global theorem is inferred until this assembly issue is resolved.

Sources: the exact actual reduction and geometric kernels are the frozen
`linear-surplus-and-attainable-kernel-jets/nu3/` proofs. The support
enumeration, determinant coefficients, normal identity and partition
coverage are independently recomputed in `verify_eleven_local.py`, with
full data in `ELEVEN_LOCAL_CHECKS.json`.
