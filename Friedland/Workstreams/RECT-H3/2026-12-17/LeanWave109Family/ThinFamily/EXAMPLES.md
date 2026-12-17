# Two symbolic unbounded families (paper-level membership)

The following are algebraic certificates of membership in the *current
uncertified-callback predicate* ThirdThinLeft109, not a generated list
of pointwise checks. ThirdThinFamily109.lean separately verifies
Family A's GridSpan and membership in ThirdThin107 already for k≥6.
The extra exclusions for ThirdThinLeft109 and Family B remain the
paper-level proofs in this note, not additional Lean declarations.

## A. The smaller uniform count works

For every integer k≥11, take
[
 a=5k,quad b=20k-2,quad c=25k-1,quad
 L=25k-4,quad D=L+c=50k-5,quad u=2k.
]
Then ab=uD, so R=cu exactly, E=uL, and v=σ=0. The new matching
adapter applies, using u owners rather than the canonical s. In
particular this is not a result about a bounded table.

Indeed f(u+1)=(u+1)(L-u)≤uL=E since
L≤u(u+1) for k≥6; hence the actual canonical s satisfies s≥u+1.
Thus E≤sL and R<cs. Divisibility by the first axis fails:
R=5k(10k-1)+3k, with nonzero remainder 3k < 5k. The direct-four
expression is larger because a(2b+3)-4R=3k>0. The strict dimensions
and the four exceptional fixture exclusions follow from k≥11. The
remaining arithmetic side conditions of ThirdThin107 are exactly
third_canonical_thin_bounds105. The catalog and supplement first
axes are ≤54 and ≤33 respectively, and the joint-hit axes are
9,19,20,24. Therefore these witnesses are outside ThirdUnifiedHit109.
We also have b<6a, so they are not in the earlier analytic range.
(The condition k≥11 is only to make the last nonoverlap immediate.)

## B. The uniform matching gate genuinely fails

For every integer k≥6, take
[
 a=10k,quad b=40k-1,quad c=50k,quad
 L=50k-3,quad D=100k-3,quad u=4k.
]
Here ab-uD=2k and
[
 R=cu+k+1,qquad E=uL+k-1,qquad
 v=k+1,qquad σ=97k-3.
]
These are exact ceilings: the remaining
numerator after subtracting cuD is c(2k)=100k², strictly between
kD and (k+1)D inclusive on the upper side, so the added rank is k+1.
Then σ<vL, because vL-σ=50k(k-1)>0. Thus no uniform owner count
fits both the slot and budget tests. This is **not** a counterexample
to GridSpan or H3.

Here f(u+1)≤E again since L-u(u+1)≤k-1 for k≥3. Consequently s≥u+1,
E≤sL, and R<cs because v<c. We have a∤R since 0<k+1<10k,
whereas a divides cu. Also a(2b+3)-4R=6k-4>0, giving the direct-four
exclusion. These strict formats avoid all four fixture dimensions.
The remaining ThirdThin107 bounds follow from the canonical
shortage theorem, as in Family A. The first axis is at least 60, so
none of the two catalogs or joint hits apply, and b<6a excludes the
old analytic gate. This gives an explicitly nonempty infinite
subfamily of ThirdThinBeyondMatching109; genuine nonuniform owners
or other geometry remain necessary.

## Optional family replay

Import the checked ThirdThinRemainder109 module, then build
ThirdThinFamily109 with the same strict options and replay using
`leanchecker -v ThirdThinFamily109`. Build 5.864s / 3,259,776 KiB;
replay 11.631s / 2,833,216 KiB. Both declarations use only standard
axioms. The family file is not imported by the signed adapter.
