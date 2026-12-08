# Near-cube scope audit: the rank statement is already covered

Date: 2026-12-08. Base research snapshot: `379710d8598533955cb30991f5e45adf193c2632`.
This note checks the scope of the collision-normalized receiver question. It
does not establish the prescribed simultaneous collision minor.

Let `G >= 1`, put `m = 3(G+1)`, `a = 3G+2 = m-1`, and
`r = m^2/3`. Odd `G` is the subfamily relevant to odd first axis. Set
`L = 2m-2` and `H = m^2-r = 2m^2/3`. The perfect count is

```
r(a+2m-2) = a m^2.
```

The whole rank family follows from the repository's previously proved exact
local pair/triple formulas and primitive Pluecker divisibility. In particular,
it must not be listed as a previously uncovered generic-rank family.

## Existing local bounds give a small global corank

Split `A` as `G` three-dimensional summands and one two-dimensional summand.
Assign `m+1` pure points to each triple, and `2m/3+1` pure points to the pair.
There are exactly

```
G(m+1) + 2m/3 + 1 = m^2/3 = r
```

points. This promotes the one formerly mixed point entirely into the pair;
there is no assertion that it still supplies mixed arms to the other groups.
All first arms remain, so every group sees all `r` radial pairs.

For a triple the exact local corank is

```
[3H - (m+1)L]_+ = 2.
```

The local theorem applies because `m >= 6` and
`m+1 <= floor(4m/3)` (indeed `m/3 >= 2`). For the pair the local corank is

```
[2H - (2m/3+1)L]_+ = [2-2m/3]_+ = 0.
```

The older unequal-pair theorem already suffices: with
`t = 2m/3+1`, its external-count condition is

```
r-t - t(m-t) = (m/3)(m/3-1) >= 0,
```

and `2 <= t <= m`. Each local rank condition is a nonempty polynomial open
on the same irreducible space of actual factors: projection to the factors
used by one group is surjective. Their finite intersection is nonempty.
Consequently the unrestricted generic corank `delta` satisfies

```
0 <= delta <= 2G = 2m/3-2 < m.
```

This is an upper bound for the unrestricted generic corank, not equality
for the promoted special configuration.

## Divisibility closes the rank statement

The primitive Pluecker theorem applies to unrestricted actual generic
triples in every positive format and every `r >= 1`. It gives

```
lcm(gcd(r,a), gcd(r,m)) | delta.
```

Here `r = m(m/3)`, so `gcd(r,m)=m`. Thus `m | delta`; the preceding strict
upper bound forces `delta=0`. The parameter count supplies the reverse
generic-rank inequality, so the generic rank equals `r`.

The original full tangent matrix therefore has a nonzero maximal minor.
Its polynomial degree is at most `2 a m^2`, yielding the required fixed
integer factors in `0,...,2 a m^2` by the usual finite-grid argument. This
is an existence proof on the unrestricted factor space. It does not locate
that minor in the collision-normalized family.

## What remains a valid construction question

The prior collision question keeps `G` triple groups with `m+1` pure points,
one pair with `2m/3` pure points, and one actual mixed point. Each triple is
specialized to a colliding pair, then two genuine difference rows cut its
four-dimensional special conormal to an attainable two-plane. The pair
conormal has dimension `4m/3`. One asks for the actual mixed map

```
(direct_sum_G K_g) direct_sum K_pair -> C^(2m-2)
```

to be injective for one common actual factor tuple. Its square size is
`2G + 4m/3 = 2m-2`. Unrestricted generic full rank does not imply that this
prescribed degeneration has full normalized rank. Individual group image
dimensions also do not imply independence of their sum. The general
collision minor therefore remains a legitimate method question, but a
solution would not be a new rank family.

## Sources inspected

All repository paths below are relative to the base snapshot.

- `Friedland/Research/2026-12-08/overmarked-square-tiles/PROOF.md`:
  exact triple partial tangent theorem, including `t=m+1`.
- `Friedland/Research/2026-12-07/unequal-pair-partial-rank/PROOF.md`:
  exact pair formula under the displayed external-count hypothesis.
- `Friedland/Research/2026-12-05/primitive-plucker-corank-divisibility/PROOF.md`:
  unrestricted generic corank divisibility, with primitive tuple argument.
- `Friedland/Research/2026-12-08/quadruple-satellite-merging/PROOF.md`:
  existing scalar pure allocation plus divisibility criterion.
- `Friedland/Research/2026-12-08/collision-normalized-jets/PROOF.md` and
  `verify.py`: the more restrictive attainable collision construction.

The parent independently checked Friedland's original paper,
arXiv:0805.3777v5, Section 5, equation (5.6), which already includes perfect
formats `(n-1,n,n)` when `3` divides `n`. No literature priority is claimed.
This note audits the internal proof route as well; its conclusion does not
depend on the finite `G=1,3,5,7` computations.
