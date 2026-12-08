# Independent review of the eleven-fourteenths both-parity tail

2026-12-08 JST. Reviewed source:
`../IMPROVED_BOTH_PARITY_TAIL.md`, SHA256
`a1438ff4db90057d86a18a6f7bef467bf1845b9374e3a04bbd98c132e747a060`.
Reviewer: the nu1 agent, independent of the tail author. **PASS** for
the paper deduction and its original-factor quantifiers.

The geometric nu1 input has separate independent reviews. This audit
checks the arithmetic deduction from that input and the frozen full
nu3 theorem; it does not assert a Lean formalization of the geometry.

## Endpoints and critical counts

The nu1 endpoint is exactly G1_new=4 floor(3a/7)-a. The nu3 endpoint
and its epsilon correction are unchanged: the inequality
11k+(k mod 2)<=10a is equivalent to 11k<=10a because its slack has
the parity of k. Thus both complete cap intervals include every
smaller positive admissible critical remainder.

The identities gamma*D=C+4sigma and q*gamma-Z_nu(gamma)=sigma,
with 0<=sigma<D, imply that gamma is the smallest integer in its
residue class above C/D. This gives the endpoint-inclusive threshold
M_nu(g) within its own parity, with no omitted ceiling carry. The
point budget is exactly aq+k=R_a(m). Both expected-core hypotheses
and the extension to smaller remaining conormals are the ones supplied
by the full inputs.

## Why the exact contiguous start is M3-1

The floor bounds give

    G1_new-G3 >= (6a-264)/77>2  for a>=257.

The value G3+2 has the nu1 residue and lies within its cap. The strict
difference Theta(G3)-Theta(G3+2)>2 exceeds the entire less-than-two
parity-rounding allowance. Hence M1(G1_new)<M3(G3). These two integers
have opposite parities. Therefore M3-1 is already covered by the nu1
interval and M3 starts the nu3 interval, proving the contiguous tail.
Conversely M3-2 belongs to the nu3 parity and fails its exact cap
inequality. This justifies the stated minimality only relative to
the two complete cap intervals, as the paper correctly specifies.

## Uniform and sharper bounds

I independently recomputed both rational identities Q-F1 and Q-F2,
their expansions at b=a-257, and the exact polynomial division of F2.
The displayed positive coefficients prove Q>max(F1,F2) for all real
a>=257. Combining this with the integer floor losses proves the stated
uniform bound ceil(11a^2/14+10a+600) for every odd integer a>=257,
without enumeration. The reviewed final source states this integer
scope explicitly; no real-variable extension of the floor estimate
is used.

For a>=1277 the second nu3 floor is minimal, since the underlying real
comparison is exactly a>=1276. The remainder in its division satisfies

    4747/343+148720/[343(7a-40)]<=14  for a>=392,

with equality at a=392. Subtracting one for the contiguous start gives
the sharper sufficient bound ceil(11a^2/14+83a/98+13). This use of the
parity subtraction is consistent with the strict M3<F2 estimate.

I independently recomputed all nine comparison-table rows from the
exact integer ceilings. Every G1_new, G3, preceding published start
and new M3-1 value agrees. In particular the one-unit changes at
a=265,275 come only from parity interleaving, as stated.

## Original factors and scope

The grid is obtained from one original N-square tangent minor, N=am^2,
of degree at most 2N in each actual factor coordinate. Its nonzero
Cartesian-grid evaluation fixes x,y,z before the universal quantifier
over the target tensor. All three tangent arms and exactly R_a(m)
triples are retained. Dominance gives the generic-rank upper bound;
the dimension bound gives equality. This is not an assertion that
every tensor has CP rank R_a(m).

Earlier bands and isolated formats remain part of the coverage union.
The unbounded smaller-width parent is not declared solved. Arithmetic
controls protect transcription; the quantified geometric inputs remain
separately reviewed paper theorems.
