# Independent review of five-slice partial tangents and pure allocation

2026-12-08 JST. Reviewer: the nu1 agent, independent of the five-slice
author. **PASS as a paper proof with finitely many fixed exact templates.**
This audit does not assert geometric Lean verification.

| Source in `../literature/` | SHA256 |
|---|---|
| `FIVE_SLICE_PARTIAL_TANGENTS.md` | `e0b7ff51fa6bfad77cf86a266d82405e6d9ee71e43c37dbf92d4bf0b055a3f42` |
| `five_slice_templates.py` | `c09c60067b941f8d187b96e2a35f157e06889801870313d5944ec5db367bcca9` |
| `FIVE_SLICE_ALLOCATION_COROLLARY.md` | `67a7a2d0ec8cf97c7dc8c17e944cb4311afbafaf07b5a0c11cdac6cef862e6c7` |

## Dimensions and actual sectors

Substitution of m=v+2q+p and t=v+5q+2p gives exactly
3v(v-1)+p(4v+p-6)+q(6v+2p-15) for D. It is positive for v>=5.
The v0-plus-five-block decomposition has the stated total width and
own count. I checked every diagonal and ordered cross count. The only
negative formal sector corank is -15 on each width-two satellite
diagonal, whose actual conormal is zero. Thus D0=D+15q exactly.

The satellite diagonals are full because their generic radial products
span the four two-by-two matrix coordinates. The ordered cross of two
satellites is generically full as well. For an explicit isolated witness,
one may take first factors e_i on one side and e_i+e_(i+1) cyclically on
the other, with adjacent binary long directions distinct. Each equation
then separates two independent binary annihilator covectors; every
remaining binary covector is evaluated at two independent directions.
This verifies the claimed nonempty cross-rank open. Such a convenient
basis is not imposed on all satellites simultaneously. Their first
factors remain free, as the final source explicitly requires.

## Actual derivative rows and the projected checker

The checker computes local dependences in all twenty satellite diagonal
coordinates, using the forty-five literal local rows. The echelon
operations are applied to each row and its derivative with the same
coefficients. A row reducing to zero therefore gives the derivative
of a constant local dependence. At zero this relation vanishes in the
entire global tensor space, since its original rows are supported only
in that satellite diagonal. Dividing the corresponding deformed row
combination by tau gives a polynomial actual-span row for nonzero tau.

Its first-order support is precisely the two anchor-satellite crosses.
First-arm second-order anchor terms vanish at the normalized zero
parameter. Different satellites have disjoint cross supports, so the
verified gain fifteen per satellite adds. The code's omitted coordinates
are satellite diagonals and satellite-satellite crosses, already full
at zero. Projecting them out therefore loses no surviving conormal
condition. This is a valid quotient, not an assumed independent receiver.

In cross-package mode the checker adds the whole anchor diagonal only
to test the projected cross rank. Those coordinate rows are not counted
as actual external probes in the theorem. The subsequent triangular
argument is exactly what permits this projection while postponing the
anchor itself.

## Every external prefix and shared-anchor openness

Each ordinary sector has dimension divisible by five. A package of
five satellites has dimension 5sigma, also divisible by five. Its probes
have independent projected cross coefficients and may have anchor
components. Solving their cross equations expresses those cross
coordinates in terms of anchor variables and introduces no independent
anchor constraint. Probes in the final anchor-plus-q0 package do not
involve the already eliminated cross packages. Thus the complete matrix
is block triangular, including prefixes that stop before a package is
filled. All components before the last have dimensions divisible by
five, and the final template handles the sole possible remainder.
Every global prefix consequently gains min(5E,D).

The anchor parameter type is the same in every template that shares it:
coordinate long factors with variable first factors for p=0, and fully
variable own points for p=1,2. The package and ordinary-cross projections
are unrestricted within those types. Pivot determinants and their
cleared-denominator rank polynomials are nonzero on one irreducible
block-supported parameter space, so their finite product is nonzero.
The satellite-satellite full-rank opens remain available in that same
space. This validates simultaneous use of the local certificates even
when their individual numerical witnesses are different.

I inspected the exact elimination and row-generation code and checked
all four saved JSON collections: 90+16 records per prime, 212 in total,
all individual jet gains equal fifteen, and every stored prefix equals
min(5e,D) with the stated local D. This audit did not repeat the entire
two-prime execution. The finite list consists of fixed-size certificates;
the all-width conclusion is supplied by the block proof above.

## Allocation corollary

For the five-dimensional group, the inequalities in the corollary give
n5>=m and n5+1<(5m-17)/2 for every a>=13,m>=a. The gap estimate is
minimized at m=a, then a=13, where it equals 715/74>19/2. The simpler
range indeed implies v>=5 for each of the three residues p, so both
own counts are permitted. The older group sizes use their separately
proved local ranges.

Each group's selected partial system has conormal [dH-Lt]_+; one
promotion kills its residual e_d. All remaining labels give the full
first arms in every group. The common-factor opens intersect, and
any unused long arms can only further reduce the original conormal.
Thus the sum B is a valid upper bound. The largest-residual allocation
is the elementary scalar exchange optimum, and k>=0 follows from
aH/L<=r. The inherited divisibility criterion then applies as stated.

The rejected width-four anchor is correctly explained by a fixed
twelve-dimensional anchor subspace seen by at most one equation per
probe. Its failure is a specialization obstruction, not a counterexample
to an unrestricted generic formula. No joint mixed-arm independence
is assumed in either the partial theorem or its allocation corollary.
