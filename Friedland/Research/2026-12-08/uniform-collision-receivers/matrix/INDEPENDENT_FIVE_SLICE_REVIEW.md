# Independent five-slice theorem and allocation review

Date: 2026-12-08. Reviewer: collision-matrix agent, independently of the
five-slice author. Result: **PASS** for the paper proofs and the stated
scope. This is not a Lean kernel certificate.

Reviewed final candidates:

- `../literature/FIVE_SLICE_PARTIAL_TANGENTS.md`, SHA256
  `e0b7ff51fa6bfad77cf86a266d82405e6d9ee71e43c37dbf92d4bf0b055a3f42`;
- `../literature/FIVE_SLICE_ALLOCATION_COROLLARY.md`, SHA256
  `67a7a2d0ec8cf97c7dc8c17e944cb4311afbafaf07b5a0c11cdac6cef862e6c7`;
- `../literature/five_slice_templates.py`, SHA256
  `c09c60067b941f8d187b96e2a35f157e06889801870313d5944ec5db367bcca9`.

## Geometric assembly

The width/count decomposition is exact: `m=v+2q+p` and
`t=v+5q+2p`. Independent expansion confirms

```
5m^2-t(2m+3)
 =3v(v-1)+p(4v+p-6)+q(6v+2p-15).
```

The six sector types have the stated dimensions. In particular, an
ordered anchor-satellite sector has corank `5h-2t0`, the two together
have `10h-4t0`, and the satellite's formal diagonal corank is `-15` while
its actual diagonal is full. This accounts for exactly the `15q` excess
before derivative rows.

The checker computes constant local dependences using the complete
20-dimensional satellite diagonal before projecting their derivatives.
The derivatives of its local first, second, and third arms have exactly
the indicated two cross supports. Terms in the anchor diagonal from
the product of two tails occur only at order two, and hence do not
pollute the first derivative. Distinct satellite jets have disjoint
ordered cross supports.

The omitted satellite diagonal and inter-satellite sectors are full
on nonempty opens in the same actual parameter family. The final text
correctly keeps all own first factors as variables. A special basis
used to prove one isolated minor nonzero is not imposed simultaneously
on every satellite. This is necessary for the shared-factor open
argument, and the final text states it explicitly.

## External probes and simultaneous parameters

A probe on an ordinary ordered sector has only that sector as support.
A probe supported on the anchor and one satellite package can also have
an anchor component; the remaining non-cross components belong to the
already full satellite sectors. Quotienting the entire anchor in each
five-satellite template therefore proves the precise triangular
statement needed by the global assembly. Earlier cross pivots remove
those package coordinates, while the final joint template has no
coordinates in earlier packages.

Every package before the final one has dimension divisible by five.
Thus concatenating optimal local probe prefixes proves every global
prefix, including a prefix that stops inside a package. This would not
follow from saturation-only certificates, but the recorded inputs do
contain every prefix.

The parameter types in the actual checker match the paper: coordinate
long lists on unpadded anchors and ordinary blocks, unrestricted lists
on padded anchors and satellites, and unrestricted satellite tails in
the anchor. The cross and joint templates share these parameter types.
Hence their nonempty opens genuinely pull back to the same irreducible
block parameter space. Adding the normalized polynomial rows and then
specializing to a nonzero deformation parameter returns to the
original tangent span.

## Automatic five-group range in the allocation corollary

Writing `r=am^2/(a+2m-2)+eta`, with `0<=eta<1`, gives the displayed
identity for `H/L`. The lower estimate for `n5` has a manifestly positive
numerator:

```
5m^2/(3m-2)-5/(2m-2)-m
 = (4m^3-19m+10)/((3m-2)(2m-2)) > 0       (m>=13).
```

The upper margin is valid because `m/(a+2m-2)` increases in `m` for
`a>2`, and `a(a-2)/(3a-2)` increases in `a` with derivative numerator
`3a^2-4a+4`. At `a=13` the margin is `715/74>19/2`.
Thus `n5>=m` and `n5+1<(5m-17)/2` hold uniformly.

For completeness, the exact residue relation for a five-group count is
`3v+p=5m-2t`. Therefore the simpler range
`t<=floor((5m-17)/2)` implies `v>=5` for all `p=0,1,2`; no residue
class is omitted.

The scalar allocation is valid: every base group has residual `e_d`,
one promotion kills it, and `sum c_d n_d<=aH/L<=r`. Selected groups use
their full own tangents; unused marks still supply all first arms.
All local rank opens meet on the same actual factor space. Taking the
largest residuals is the elementary optimal scalar selection, and the
primitive-Pluecker congruence applies only to the unrestricted generic
corank upper bounded by this construction.

The final allocation example was checked separately. For `(a,m,r) =
(13,22,115)`, `H=369,L=42`; the size-three base is `n3=26,e3=15`, and
the size-five base is `n5=43,e5=39`. Thus the partition `3+5+5` uses
112 base marks and all three remaining promotions, giving own counts
`27,44,44`. Its signed local coranks are `-27,-3,-3`. The five-group
parameters are exactly `q=7,p=1,v=7`, and the triple count `27` lies
in the previous `m <= t <= floor(4m/3)` range. Also
`114*55=6270 < 13*22^2=6292 <= 115*55=6325`, so 115 is the critical
count. No literature novelty follows from this allocation.

The added comparison script was read in full. It exhausts partitions,
uses the proved largest-residual scalar selection, and compares the
same divisor rounding on both menus. The stated domain has
`sum_(a=13,15,...,51)(9a+1)=5780` formats. Its saved totals match the
final prose. This review does not independently claim a replay of the
entire comparison scan.

## Executed review controls and limits

The exact elimination source was read in full. Independently checked
all 212 archived template records for completeness, prime, dimensions,
jet gain, and every expected prefix. Two symbolic polynomial identities
were checked separately. Results and report hashes are in
`FIVE_SLICE_REVIEW_CONTROLS.json`.

This review did not rerun every modular rank computation. It audits the
actual row generator, the saved certificate structure, the symbolic
assembly, and the allocation inequalities. It does not assert that the
full assigned parent or the global geometry has been Lean verified.
