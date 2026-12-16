# A two-owner collision for both remaining short twelve-row starts

Write `T(a,b,c;r,x,y,z)` for the actual Split26 interpolation problem:
`r` pure rank-one owners with all three tangent arms, and `x,y,z`
extra first, second, third arms. For example a third arm is
`x_i ⊗ y_i ⊗ C`. In the argument of T, lower-case x is a count, not a
coordinate. The ground field is ℂ. “Spans” always means one choice of
all factors works for every output.

This is a mathematical proof using sixteen ordinary Route leaves
catalogued below, with a separate ordinary-Lean implementation.
A route-search output, a gluing plan or this note is not a Lean receipt.

## Simultaneity principle

A matrix whose entries are polynomials in finitely many free coordinates
has full row rank on a nonempty Zariski open set as soon as this happens
at one point. For any finite list of such conditions, choose one nonzero
witnessing minor for each. Their product is nonzero in the coordinate
polynomial ring over ℂ, so there exists a simultaneous point. In
particular the minors may reuse coordinates. If two slots must be equal
we pull back to one common slot **before** this argument. Deleting a
column below can only decrease the span. These facts ensure that none
of the specializations presupposes genericity on a closed rank locus.

Use labels `p ≠ q`. Split the third axis `C=C₀⊕C₁`, of dimensions
`k,l`. Place `u` low owners wholly on `C₀` and `R=r−u` high owners
on `C₁`. The high owners include p,q. Give these two **the same**
high third factor w. Their actual third factors are `(0,w)` for p
and `(v,w)` for q, where `v∈C₀` is freely chosen. All other high
owners have zero low third component.

```
(a,b,c;r)          k    l    u    R    n
12,120,124;703     3   121  17   686   6
12,139,141;811     4   137  23   788   6
```

Here n is the number of C-arms in the singleton low B-split below.

## Genuine projected columns

The high projection is `T(a,b,l;R,0,0,u)` with the equality of the
high third factors of p,q. The low-supported columns include
`T(a,b,k;u,0,0,R)`: take the low owners’ first and second arms, their
low third velocities, and the low third velocities of the high owners.
There is one additional low-only column: choose the first velocity of
q to be `x_p` and the second velocity of p to be `−y_q`. The actual
output is

`x_p ⊗ y_q ⊗ (v,w) − x_p ⊗ y_q ⊗ (0,w) = x_p ⊗ y_q ⊗ (v,0)`.

First realize a prescribed high output and then correct the low
residual by low-only columns. The expressions defining both ranks are
polynomial on the common, already identified parameter space. Every
low choice of owner factors, high first/second factors and v is
allowed there, and every high choice satisfying the equality is allowed
there. Thus the two rank conditions can be specialized simultaneously.

## Low chamber with the one extra column

For **this rank condition only**, split B into a line and dimension
`b−1`. Place all low owners on the latter. Of the R extra third arms
place n on the line including q, the other `R−n` on its complement
including p. The ordinary complement problem is
`T(a,b−1,k;u,0,0,R−n)`. The line gets u second arms projected from
the low owners, n third arms and the extra column. On the line write
`y_q=αe`. Require `α≠0`, a nonempty open condition.
After division by α, the column is equivalent to one complete
second arm because B here is one-dimensional. Its two fixed factors
are `x_p,v`. Neither occurs elsewhere on the line: the arm of p is
in the complement. Thus the line is `T(a,1,k;0,0,u+1,n)`. All slots
within each ordinary child can be assigned arbitrarily before imposing
the two rank conditions and `α≠0`. This specializes the actual low rank
condition including its linked extra column.

## High chamber with the collision

For the high rank condition only, split B into `b₁,b₂`. Put p in
the first group and q in the other; group i has `hᵢ` owners and
`zᵢ` of the u free third arms. Then `Σhᵢ=R`, `Σzᵢ=u`. Each side
is `T(a,bᵢ,l;hᵢ,0,R−hᵢ,zᵢ)` with one marked B-arm (from the opposite
owner) sharing the third factor of its marked owner. This is the only
within-child identification: the opposite owner's first factor is
free. Both sides use the same high w, so common specialization on
that one slot yields the two sides together.

For one marked side write `(P,H,Z)=(bᵢ,hᵢ,zᵢ)`. Split its third
axis as `j + (l−j)`. Put E owners and F B-arms in the first piece,
including the marked owner and marked B-arm. The second piece is
ordinary `T(a,P,l−j;H−E,0,R−H−F,Z+E)`.
The first piece still has the mark, and has `Z+H−E` extra third arms.
Every ordinary child slot in the second piece is free: the foreign
owner is visible only by first and second factors, not its third one.

In the first piece, split A into a line and dimension `a−1`. Put all
E owners and all third arms in the latter. Put G B-arms on the
line, including the marked one. The complement is ordinary
`T(a−1,P,j;E,0,F−G,Z+H−E)`. On the line discard the first arm from the
marked owner. That leaves `T(1,P,j;0,E−1,G,0)`. The marked B-arm's
third slot is now free because the projected owner that used it has
been discarded. Conversely the complement sees the marked owner but
not the marked B-arm. Each witness thus lifts individually to the
same ambient free-slot space; the finite intersection argument supplies
one simultaneous witness. The rank proof actually works for any size
of this first A part where the two corresponding ordinary witnesses
exist.

```
b    P   H    Z     j    E    F    G
120  60  349   2    21   61   58   20
120  60  337  15    16   61   27   15
139  68  382  15    75  137  305   73
139  71  406   8    37   73  145   36
```

## Ordinary witness catalogue

The first two entries for each target are the low line and low
complement. Each subsequent triple is the high A-line, A-complement,
and second C-piece. `PairRoutes39.lean` supplies each with all
specializations and permutations down to the `SplitRoute25` constructors.
The only non-unit base is the established explicit integer right inverse
for `T(2,2,3;0,3,3,0)`. Interpret each route by `Split26.route_sound
Split26.small_realized`; the preceding argument supplies the actual
rank-one derivative. Finally apply `Split26.grid_of_realized`, so
the official integer factors (on the same grid) are chosen before
the quantification over output tensors. Both ceilings have slack exactly
two: `703·254−12·120·124 = 811·290−12·139·141 = 2`.

```
route120_0  12 1 3 0 0 18 6
route120_1  12 119 3 17 0 0 680
route120_2  1 60 21 0 60 20 0
route120_3  11 60 21 61 0 38 290
route120_4  12 60 100 288 0 279 63
route120_5  1 60 16 0 60 15 0
route120_6  11 60 16 61 0 12 291
route120_7  12 60 105 276 0 322 76
route139_0  12 1 4 0 0 24 6
route139_1  12 138 4 23 0 0 782
route139_2  1 68 75 0 136 73 0
route139_3  11 68 75 137 0 232 260
route139_4  12 68 62 245 0 101 152
route139_5  1 71 37 0 72 36 0
route139_6  11 71 37 73 0 109 341
route139_7  12 71 100 333 0 237 81
```
