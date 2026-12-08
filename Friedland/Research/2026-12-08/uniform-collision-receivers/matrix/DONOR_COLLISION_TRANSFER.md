# Localized donor collisions and simultaneous actual receiver jets

Date: 2026-12-08. General transfer lemma and a complete uniform
construction. This supplies an actual multi-group deformation; it does
not extend the known generic-rank coverage of the near-cube family.

## 1. General transfer lemma

Let `A=A_0 direct_sum A_1 direct_sum ... direct_sum A_G`. All initial
points are pure in one of these first-factor summands, and all use the
same actual long factors. Include every original first arm. Suppose the
donor summand `A_0` has zero conormal. Write `K_g` for the conormal in
receiver summand `A_g` after its own long arms and all radial arms.

In the donor choose disjoint pairs of point labels `(i,j)` having the
same first vector at the initial parameter. Assign each pair to one
receiver group. Suppose actual vectors `u_(i,j) in A_g` can be chosen so
that, for every `g`, the joint map on `K_g` consisting of

```
F -> (F(u_(i,j),y_i,z_j), F(u_(i,j),y_j,z_i))
```

over its assigned pairs is injective. Then the original full tangent
map is surjective at an actual nearby factor tuple.

### Proof from original arms

For a pair `(i,j)` assigned to `g`, keep `x_i` fixed and replace
`x_j` by `x_j(tau)=x_i+tau u_(i,j)`. The two cross differences of literal
long-arm rows are

```
x_j(tau) tensor y_i tensor z_j
  - x_i tensor y_i tensor z_j
    = tau u_(i,j) tensor y_i tensor z_j,

x_j(tau) tensor y_j tensor z_i
  - x_i tensor y_j tensor z_i
    = tau u_(i,j) tensor y_j tensor z_i.
```

In the first difference the first term is a `B`-arm at `j` and the second
is a `C`-arm at `i`; in the second they are respectively a `C`-arm at `j`
and a `B`-arm at `i`. Thus division by `tau` yields actual row-span
members for `tau != 0`. Disjoint pairs allow all these deformations
simultaneously.

Append these divided rows to the actual tangent matrix `T(tau)`. The
result is polynomial in `tau` and has the same row span for nonzero
`tau`. At zero the original rows leave precisely the direct sum of the
`K_g`, because the donor conormal is zero. A jet assigned to `g` has
first support in `A_g`, so it vanishes on every other conormal summand.
The assumed receiver maps therefore form a block diagonal injective
map. The appended matrix has full rank at zero. Its nonzero maximal
minor is a polynomial in `tau`, so it has full rank for some actual
nonzero value. At that value the unappended original tangent matrix has
full rank as well.

No generic independence of mixed images, freely chosen quota plane,
or loss of any radial arm is used. This lemma applies to any dimensions
and any number of pairs for which its stated local hypotheses hold.

## 2. A complete uniform actual construction

Let `G >= 1`,

```
m=3(G+1),       a=3G+2=m-1,       r=m^2/3.
```

Take one donor of first dimension two and `G` receiver triples. Assign

```
t_0=2G+3
```

points to the donor and `m+1` points to each receiver. The total is
`t_0+G(m+1)=r`. Within the donor, impose `G` distinct double slope
clusters and three singleton slope clusters. The double pairs are
labelled `P_1,...,P_G`, with `P_g` assigned to receiver `g`.

For `G >= 2`, the repeated-pair donor theorem applies with

```
t=t_0,  h=G,  b=2G,  E=r-t_0=3G^2+4G.
```

Its conormal dimension is

```
2m h+b-2E = 6G(G+1)+2G-2(3G^2+4G)=0.
```

For `G=1`, its balance hypothesis does not hold. Instead use the separate
fixed `2 x 6 x 6` certificate: five donor own points, the first two with
equal first vector, and seven external first-only probes give rank `72`.
This was verified on the literal original rows over both `1009` and
`1013`; the saved integer factors prove the required nonempty open.
This base is a certificate for this donor degeneration, not an appeal
to the unrestricted known rank of the format.

Every receiver has `m+1` own points and
`E=m^2/3-m-1` external first-only probes. Its two labels in `P_g` are
external. The tagged triple receiver theorem gives a nonempty open
where its conormal has dimension two and its two actual cross jets
using `P_g` are injective for an actual `u_g in A_g`.

All these opens coexist. To justify this precisely, use the affine
parameter space consisting of the common `y_i,z_i`, the receiver own
first factors, the donor slope values (distinct between prescribed
clusters), and the independent `u_g`. For the donor, projection to its
own and external factors is unrestricted except for the imposed slope
clusters, exactly the family of its theorem. For a receiver, the donor
first factors do not appear in its radial equations; all its external
long pairs, including the two tagged donor labels, are free. Thus every
stated rank condition pulls back to a nonempty open of the same
irreducible parameter space. Their finite intersection is nonempty.

At an intersection point, move the second member of `P_g` from its
donor first vector to that vector plus `tau u_g`. The general transfer
lemma applies, producing a uniform all-`G` actual tangent witness at the
perfect count `r`.

## 3. Scope and relationship to the earlier collision question

This uses a different specialization from the prior arrangement of
colliding pairs inside every receiver triple and one common mixed
point. Here collisions are concentrated in a saturated donor and their
jets are routed to distinct first summands. The generic rank statement
for `(m-1,m,m)`, `3 | m`, was already known and already follows from the
repository's local formulas plus corank divisibility. The result here
is a complete actual simultaneous construction and two reusable local
lemmas.

The transfer theorem does not by itself establish donor saturation or
tagged receiver injectivity at arbitrary critical `(a,m,m)`. For a new
format those hypotheses must be proved with its actual point budget.
In particular, the mere inequality between total source and receiver
dimensions does not supply the tagged maps. No claim is made that the
earlier single-mixed-point normalized determinant is now proved.

As usual, any full original tangent minor has degree at most `2am^2`.
The finite-grid lemma therefore converts existence to fixed bounded
integer factors before quantifying over a target tensor. The general
geometry in this note has not been formalized in Lean.
