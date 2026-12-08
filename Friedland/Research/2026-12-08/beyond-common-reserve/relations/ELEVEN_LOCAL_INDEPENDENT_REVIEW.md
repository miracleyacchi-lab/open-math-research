# Independent review of the eleven-slice local column theorem

2026-12-08 JST. **PASS, as the stated all-dimensional local paper
theorem.** The reviewed artifact is `ELEVEN_LOCAL_COLUMN_THEOREM.md`,
SHA-256 `c55b96ab0d440ef9b015d00e3ecdf9e26369d747f0713cfe1b66a6efd8604a09`.
The reviewer independently checked the complete proof and reconstructed
all eight displayed support determinants. This is not a Lean check and
does not certify the still missing global allocation argument.

## Hyperplanes and their exact exception

The five-by-four matrix `XD^(-n)C_L` has the inherited four distinct
geometric bases and nonzero column factors for n>=L+2. Thus M_n is
injective from the six-dimensional W into the seven-dimensional
quotient. Its image is a hyperplane H_n.

The displayed normal formula follows by taking the coefficient vector
of the degree-four polynomial with those geometric bases as roots.
For q=2^n, multiplication by q^10 gives even coordinates c_j and odd
coordinates `q c_j+q^-1 c_(j-1)`, including both boundary coordinates.
The tenth coordinate is c_4=1 and the first coordinate is q c_0 with
c_0 nonzero. Thus the hyperplanes are pairwise distinct for different
integer exponents. The all-equal seven-column exception is both real
and exactly as stated.

## Support vectors and uniform determinants

Every listed support vector was checked against the consecutive-triple
equations X alpha=0. The supports in a multi-group row are disjoint.
Their total coordinate dimension is at most seven, and the displayed
four complementary rows guarantee that the quotient is injective on
their union. A support longer than its group causes no problem: the
rectangular generalized Vandermonde matrix still has full column rank.

An independent SymPy construction used the kernel formulas directly,
formed all eleven rows of C_L with symbolic z=2^L, and recomputed the
eight four-row determinants. Every coefficient and every absolute
lower-coefficient/leading-coefficient ratio agrees with the artifact.
The largest ratio is `42843571/883<2^16`. Leading-term domination
therefore proves nonvanishing for all L>=16. The complementary
even-row minor also independently factors as

    -292950 z^2(z-1)(z+1)(z^2-32)(z^2-8).

The single repeated groups of six or seven columns have the required
nonzero entries on their stated supports. Positive-node generalized
Vandermonde independence covers every allowed set of distinct
exponents, not just a finite sample.

## Singleton completion and all multiplicity patterns

For the repeated source variables, independence is a nonempty open.
For every singleton exponent n, the condition that the repeated span
is not contained in H_n is a further nonempty open: some exponent m
in any repeated group differs from n, and H_m is not contained in H_n.
The witnesses for these different open conditions need not have the
same supports. They lie in the same irreducible full parameter product
of copies of W, so the conditions can be imposed simultaneously.

After fixing such a repeated span R of dimension r, every singleton
hyperplane projects onto V/R, because its intersection with R has
dimension r-1. Thus singleton choices can finish an independent family.
The eight multi-repeated support patterns, the one-group construction,
and the all-singleton hyperplane argument exhaust the partitions of
seven. Adding dummy source indices handles fewer columns without
changing the conclusion for the original columns.

## Scope retained

The theorem is valid for at most seven cells, L>=16 and n>=L+2, with
the unique stated exception. It provides actual local columns in the
paired quotient. It does not show that every global inside-W plane can
be assigned to 9/11 or coupled 10-slice blocks with a nonzero shared
factor determinant. In particular, a local seven-column all-equal
group cannot be used as a valid leading factor in an assembly. The
reviewed file explicitly retains that remaining obligation.
