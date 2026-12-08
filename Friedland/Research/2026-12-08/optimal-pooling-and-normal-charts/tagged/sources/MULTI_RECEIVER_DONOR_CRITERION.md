# An all-dimensional actual donor criterion

Date: 2026-12-08. This is a sufficient theorem with explicit integer
hypotheses and actual common factors. It is not an arithmetic guess from
finite format tests. The original full Friedland conjecture remains open.

## Theorem

Let `m,v,G,D` be positive integers, with `3 | m` and `m >= 6v`, and put
`a=3G+2D`. Choose integers `t_l,p_l` for `1 <= l <= D` such that

```
2 <= p_l,                   2p_l <= t_l <= m.
```

Define

```
r=G(m+v)+sum_l t_l,       r_0=m(m+2-2v)/3.
```

Suppose

```
r >= r_0,
r-t_l >= m(m-t_l)+p_l       for every l,
sum_l p_l >= Gv.                                         (1)
```

Then `r` actual full Segre tangent spaces span `C^a tensor C^m tensor C^m`.
If `r=ceil(am^2/(a+2m-2))`, the generic rank is exactly that ceiling. The
same bounded integer factors required by the assigned square statement
follow from a maximal original tangent minor.

## Proof

Split the first factor into `D` donor pairs and `G` receiver triples.
Give receiver `g` exactly `m+v` own points. Give donor `l` exactly `t_l`
own points, with `p_l` double slope clusters and `t_l-2p_l` singleton
clusters. Include every radial arm from all `r` labels.

The repeated-pair donor lemma applies because `p_l >= 2`: its cluster
sizes are at most two, their head off-diagonal counts are either two or
zero, and the two balance conditions hold. The second line of (1) makes
its conormal zero after the `r-t_l` external probes.

Choose `Gv` distinct donor double pairs and assign `v` to each receiver.
This is possible by the last line of (1). For a receiver the external
count is

```
r-(m+v) >= r_0-(m+v)=E_0.
```

The multi-anchor tagged triple lemma provides actual first vectors for
its `v` pairs whose `2v` cross rows inject its conormal. Every tag is an
external donor label, so the hypotheses use precisely the already
present actual long factors. Additional external arms only shrink the
conormal.

All donor and receiver conditions are nonempty opens on one irreducible
parameter space. The donor slope equalities are imposed only within
the specified donor pairs, and donor first factors do not appear in a
receiver's external radial equations. Thus projection to each local
construction's parameters is unrestricted in the required sense.
The opens have a common point. Move the second first factor in each
selected donor pair into its assigned receiver by `tau u`. The
localized donor collision transfer gives full original rank at a
nonzero `tau`.

The proof retains all three original tangent arms, uses disjoint actual
point pairs, and uses the same common long factors throughout. Neither
generic corank divisibility nor independence of arbitrary receiver
images is assumed.

## A critical example with nondivisible point count

For `a=27,m=36,r=361`, take `v=4,G=7,D=3`, and for each donor take
`t_l=27,p_l=10`. Then

```
3G+2D=27,
G(m+v)+sum t_l=7*40+3*27=361,
r_0=36*(36+2-8)/3=360,
r-t_l=334=36*(36-27)+10,
sum p_l=30 >= Gv=28.
```

The expected quotient has denominator `a+2m-2=97` and numerator
`am^2=34992`; `360*97=34920 < 34992 <= 361*97=35017`, so this is the
critical count. Two donor pairs remain unused as receivers. A receiver
has one more external arm than the multi-anchor base; injection on the
eight-dimensional base conormal therefore suffices for its actual
smaller conormal. The point count is not a multiple of `m`
(`gcd(361,36)=1`). This illustrates that the theorem is not restricted
to the previously known perfect near-cube family. It is not a claim
that this numerical rank was previously unknown in the literature or
uncovered by every other repository method.

The fixed local certificates and the symbolic sector construction are
the proof inputs. No growing numerical rank survey is used as a proof.
