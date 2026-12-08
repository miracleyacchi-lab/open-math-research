# Repeated-slope pair donors and optimal external interpolation

Date: 2026-12-08. This is a general paper lemma about actual tangent spaces.
It will supply collision relations that can be sent into other first-factor
groups. It is independent of numerical tests and of corank divisibility.

## Statement

Work over an infinite field, with a sufficient number of distinct scalars
(in the application the field is `C`). Let `dim A=2`, `dim B=dim C=m`.
Take `t <= m` own points, with first vectors `(1,lambda_j)` constant within
clusters of positive sizes `n_1,...,n_s`, and distinct between clusters.
Their own long factors are generic. Put

```
h=m-t,                 b_j=n_j(n_j-1),
b=sum_j b_j,           n_max=max_j n_j.
```

Suppose

```
2 n_max <= t,                 2 max_j b_j <= b.             (1)
```

There are `E >= 0` external first-only arms `A tensor y tensor z`, with
freely chosen actual long pairs. In this repeated-slope parameter family,
the generic annihilator dimension is exactly

```
[2mh+b-2E]_+.                                                (2)
```

The second condition includes `b=0`. It is sufficient for (2), not a
necessary condition. The first condition is used only to construct a
permutation that avoids equal slopes. Every prefix of the construction
below has the maximal possible rank gain, so the assertion covers all
`E`, not just saturation.

## Conormal after the own tangents

Since `t <= m`, independent own long lists may be normalized separately to
`y_i=z_i=e_i` for `1 <= i <= t`. Write `w_i=(-lambda_i,1)` and denote the
two-component value at a matrix cell by `F_{ij} in A*`.

The full own tangent at label `i` requires `F_{ii}=0`, and every entry in
row or column `i` to vanish on `(1,lambda_i)`. Consequently:

- at a head-head cell with different cluster labels, `F_{ij}=0`;
- at an off-diagonal head-head cell inside cluster `j`,
  `F_{il}=w_j q_{il}`, with one free scalar;
- each head-core or core-head cell is a scalar multiple of the corresponding
  `w_i`;
- each of the `h^2` core-core cells is an arbitrary element of `A*`.

These are independent coordinates. Thus the own conormal has dimension
`2h^2+2th+b=2mh+b`. Every external arm gives at most two equations,
establishing the lower bound in (2).

## Actual probes in triangular order

First use one coordinate probe `y=e_u,z=e_v` at each core-core cell. This
kills its two coordinates. The first `h^2` probes have independent gains
of two. They involve no strip or head-head coordinate.

Arrange each slope cluster contiguously in the cyclic list of `t` head
indices, and let `sigma(i)=i+n_max mod t`. Since every cluster interval
has length at most `n_max` and `n_max <= t-n_max`, it is disjoint from its
translate by `n_max`; hence `lambda_i != lambda_sigma(i)`.

For every head `i` and core index `u`, use the rank-one probe

```
y=e_i+e_u,              z=e_sigma(i)+e_u.
```

Its head-head corner is zero because the two slopes differ. Its core-core
corner was killed earlier. Modulo earlier equations it is exactly

```
w_i q_{i,u} + w_sigma(i) q_{u,sigma(i)}=0.
```

The two covectors are independent. Since `sigma` is a permutation, these
`th` probes pair the `2th` strip coordinates without repetitions, with
rank gain two per probe. This stage does not use a head-head coordinate.

It remains to eliminate the `b` head-head scalar coordinates, colored by
their slope clusters. Each color has size `b_j <= b/2`, and `b` is even.
Pair all coordinates so that the two colors in each pair differ. One
explicit construction is to list colors in contiguous blocks and pair
position `k` with `k+b/2`, for `0 <= k < b/2`. The condition on block
lengths ensures different colors.

If the paired cells are `(i,l)` in one cluster and `(k,v)` in another,
use

```
y=e_i+e_k,              z=e_l+e_v.
```

The other two corners `(i,v)` and `(k,l)` lie in different clusters and
are zero from the own long-arm equations. Thus the probe gives precisely

```
w_i q_{i,l} + w_k q_{k,v}=0.
```

The covectors are independent, so it kills the two selected coordinates.
There are `b/2` probes. Every stage is triangular with respect to the
earlier eliminated sectors. Taking any prefix gives rank `min(2E,2mh+b)`;
probes beyond saturation can be arbitrary.

These are actual rank-one evaluations, not independent matrix entries.
Each nonzero minor remains nonzero on a nonempty open of the original
repeated-slope parameter space. This proves (2).

## A useful donor family

Take `p >= 2` double clusters and `s >= 0` singleton clusters, with
`t=2p+s <= m` (so `t >= 4`). Conditions (1) hold, and `b=2p`. The generic
conormal after `E` external arms is

```
[2m(m-t)+2p-2E]_+.
```

In particular it vanishes if `E >= m(m-t)+p`. Every double cluster gives
two exact independent long-arm relations, the two ordered cross tensors.
When the own quotient long-arm row count exceeds the donor target
dimension by exactly `2p`, these relations form the entire relation
space. The following donor-jet transfer uses only their explicit
identities; it does not need a freely chosen relation basis.

For `p=1` the second condition in (1) fails. No conclusion is drawn from
this lemma in that case. A separate fixed `2 x 6 x 6` certificate with
five own points, one colliding pair and seven external arms is recorded
in `TAGGED_CROSS_TEMPLATE_CHECKS.json` for the one base case used below.
