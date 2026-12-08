# A uniform two-cross receiver for overmarked triple groups

Date: 2026-12-08. This paper lemma combines the prior finite-type triple
tile theorem with one additional, fixed exact tagged template. It is not
an inference from checking a growing list of widths.

## Statement

Let `m >= 6` be divisible by `3`, and let `dim A=3`, `dim B=dim C=m`.
Take `m+1` own full tangent points and

```
E=m^2/3-m-1
```

external first-only arms. Tag any two distinct external labels `i,j`.
For a nonempty open of the common actual factors, the conormal has
dimension two, and for some actual `u in A` the two equations

```
F(u,y_i,z_j)=0,                 F(u,y_j,z_i)=0                 (1)
```

kill that conormal. The two equations use the same `u` and the same
tagged long factors already present in the radial equations.

## Reduction to one fixed tagged tile

Write `m=3n+6`. Split each long space into `n` ordinary blocks of dimension
three and one anchor of dimension six. Put three own points on every
ordinary diagonal block and seven on the anchor diagonal. Their total is
`3n+7=m+1`.

The previous `overmarked-square-tiles/PROOF.md` establishes, by actual
finite templates and common-factor rank opens, the following diagonal
and ordered cross coranks:

| Sector | Corank | External probes to fill it |
|---|---:|---:|
| one ordinary diagonal `(3,3)` | 6 | 2 |
| ordinary to distinct ordinary | 9 | 3 |
| ordinary to anchor, or anchor to ordinary | 15 | 5 |
| anchor diagonal `(6,7)` | 17 | 5, leaving two |

Every external probe can be supported in its designated ordered sector.
The two tagged probes are among the five anchor probes. All sectors
except the anchor are filled. The total external count is

```
2n+3n(n-1)+10n+5 = 3n^2+9n+5 = E.
```

The remaining two-dimensional conormal is supported entirely in the
anchor. On that fixed `3 x 6 x 6` anchor, the new exact template takes
seven own points, five external probes, and tags the first two external
probes. The literal full tangent matrix has rank `91` before the probes,
rank `106` after them, and rank `108` after (1). These are exact finite
field ranks at both `1009` and `1013`. Integer representatives and the
nonzero minors prove nonvanishing over `C`.

The source file `tagged_cross_template.py` records all actual factors and
the two-by-two restriction of (1) to the computed kernel in
`TAGGED_CROSS_TEMPLATE_CHECKS.json`. The two determinants are `590 mod
1009` and `431 mod 1013`. There are no abstract receiver entries.

## Shared factors and the uniform conclusion

The finitely many local rank conditions, including (1), are nonzero
polynomials in the same marked factors and in the assigned external
probes, after choosing pivot minors and clearing denominators. Their
product is nonzero in that polynomial ring. They therefore coexist even
though adjacent sectors share own marked factors. Each probe has its
designated support, so the sector system is block diagonal. The tagged
cross tensors also remain in the anchor sector.

This gives a witness for every `n >= 0`. Consequently the original
unrestricted tagged receiver condition is a nonempty open. A generic
configuration in that open need not retain this particular block
decomposition or this particular kernel support.

When using several receiver groups, one may use different such witness
specializations to show that each condition is nonzero on their shared
irreducible factor space. Their opens then intersect. This asserts
simultaneous rank conditions, not simultaneous independently prescribed
conormal planes.

## Several tagged pairs in one receiver

More generally let `v >= 1`, `3 | m`, and `m >= 6v`. Take `t=m+v` own
points and

```
E_0 = (3m^2-t(2m+1)-2v)/3
    = m(m+2-2v)/3 - (m+v).
```

This is a nonnegative integer. Tag `v` disjoint pairs of external labels.
There is a nonempty open where the conormal has dimension `2v` and the
`2v` cross rows from these pairs, with an independently chosen actual
first vector `u_j` per pair, inject it. The same rows inject the conormal
after any additional external arms.

To prove this, use `v` six-dimensional anchors with seven own points each
and `(m-6v)/3` ordinary three-dimensional blocks. Each anchor diagonal
retains two dimensions after its five external probes, two of which
are its assigned tags. An ordered cross between distinct anchors has
corank `3*6*6-7*6-7*6=24`, so eight external probes fill it. The other
sectors use the preceding table. The old ordinary-residual template list
does not include this new anchor-anchor type; its literal fixed template
is therefore independently certified by `tagged_cross_template.py` and
recorded in the accompanying checks, including all eight probe prefixes.

All non-anchor-diagonal coranks are divisible by three. The sum of all
initial coranks is `3m^2-t(2m+1)`, so filling every other sector and using
five probes per anchor consumes exactly `E_0`. The tagged jets are
supported in distinct anchor diagonals, hence inject their direct sum.
As before all finite local opens coexist on the same block parameter
space and then transfer to the unrestricted common-factor family.

If extra external probes are present, first select `E_0` probes containing
all `2v` tags, construct this witness, and then add the remaining probes.
The new conormal is a subspace of the already detected conormal. Thus no
assumption about the exact smaller generic conormal dimension is needed.
