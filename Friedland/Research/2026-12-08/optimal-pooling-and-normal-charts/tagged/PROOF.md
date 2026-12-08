# Optimal tagged-pair demand after extra external arms

2026-12-08 JST. This is a new paper theorem extending the concurrently
prepared actual triple-receiver construction. It is not a Lean proof or
a solution of every odd square format. Frozen dependency bodies and their
SHA-256 values are in `sources/` and `SOURCE_MANIFEST.json`. In particular,
the concurrent `uniform-collision-receivers` directory was untracked when
these copies were made; its original files have not been changed.

## 1. Exact theorem

Work over the complex numbers. Let `v>=1`, `3|m`, and `m>=6v`. Put

```
t=m+v,
E0=m(m+2-2v)/3-(m+v),
e>=0,
w=max(0,v-floor(3e/2))=ceil(max(0,2v-3e)/2).
```

Take `t` own full Segre tangent points in `A tensor B tensor C`, with
dimensions `(3,m,m)`, and `E0+e` external first-only arms. Designate any
`w` pairwise disjoint pairs of external labels. On a nonempty Zariski open
of the actual factor parameters, there are actual vectors `u_j in A`,
one per designated pair `(i_j,k_j)`, for which the `2w` scalar equations

```
F(u_j,y_i_j,z_k_j)=F(u_j,y_k_j,z_i_j)=0
```

inject the whole conormal. The same `u_j` occurs in both equations of a
pair and the long factors are the factors of the designated external
labels. The generic conormal dimension before these equations is
`max(0,2v-3e)`.

The number `w` of pairs is optimal in this interface: any `w'` pairs
supply at most `2w'` scalar conditions, whereas the dimension count
forces conormal dimension at least `max(0,2v-3e)` at every actual tuple.
Thus `w'>=ceil(max(0,2v-3e)/2)` is necessary.

When `w=0`, the assertion says that the own tangents and external arms
already span. An open in the joint factor-and-u parameter space suffices
for the construction; an open in factor space with an existential u
also follows, since a nonzero maximal minor is a polynomial in u and
its coefficient nonvanishing is open in the factors.

## 2. The existing actual anchor decomposition

Use the construction of `sources/TAGGED_TRIPLE_RECEIVER.md`: decompose
each long space into `v` anchors of dimension six, and `(m-6v)/3`
ordinary blocks of dimension three. Each anchor has seven own points,
each ordinary block three. The total own count is exactly `m+v`.

The full own tangents include independently all three derivative arms.
In an ordered cross sector the own B- and C-arm coordinates are
independent variables, even when they come from a common marked point.
The retained finite actual rank theorems fill all ordinary diagonals and
all ordered cross sectors using external first-only arms. Each anchor
diagonal receives five such arms and retains a two-dimensional conormal
`K_i`. Exactly `E0` external labels are used. Consequently the remaining
global conormal is the literal direct sum

```
K=K_1 direct_sum ... direct_sum K_v,       dim K_i=2,
```

supported in distinct anchor diagonals. In particular its values on
every ordered cross sector are zero. A chosen pair of the five external
labels in an anchor gives the existing injective two-cross tagged map.

No new parameter-independence assumption is being made: the tagged
anchor property, all sector ranks and all fills are nonempty opens on
the same block-supported irreducible factor space, as in the frozen
proof. For any designated labels we may assign those labels to the
relevant five-probe anchor sets. There are enough labels: `E0>=2v`
under `m>=6v`, as is also explicit in the frozen construction.

## 3. A single actual evaluation is injective on an anchor

For one anchor choose freely one further long pair `(b_i,c_i)`. Define

```
L_i:K_i -> A*,             L_i(F)(x)=F(x,b_i,c_i).
```

There is a nonempty open where `L_i` is injective. Indeed the retained
overmarked triple theorem in `sources/OVERMARKED_SQUARE_TILES_PROOF.md`
at `(m,t)=(6,7)` says that five external arms give corank two and six
give corank zero. The tagged property after five arms and the sixth-arm
injectivity are both open and nonempty on the same unrestricted local
factor space, so they coexist. The independent literal check in
`verify.py` also reconstructs this fact from the saved actual factors.

Thus `U_i=L_i(K_i)` is a two-plane in the common space `A*`. Applying
an invertible change to the own first factors in anchor i sends its
conormal and the evaluation image by the contragredient change. It also
transports any tagged vector u and preserves tagged injectivity. These
changes are independent for different anchors. Hence three selected
anchors can satisfy

```
U_1 intersect U_2 intersect U_3 = {0}.
```

For example three coordinate planes in `A*=C^3` have this property.
This condition is open and nonempty on the product of the three local
anchor spaces. The cross-sector rank conditions remain nonempty opens
on that same total space; no particular independent first-coordinate
change is imposed simultaneously with a fixed numerical cross witness.
Their intersection is nonempty by irreducibility.

## 4. Two actual arms remove three complete anchor kernels

Embed `(b_i,c_i)` in the ith long blocks. Add these two external arms:

```
(b_1+b_2, c_1+c_2),
(b_2+b_3, c_2+c_3).
```

Each is one genuine rank-one long pair. On the surviving direct sum K,
all its off-diagonal terms vanish because the cross sectors were already
filled. Its two vector equations are exactly

```
L_1(F_1)+L_2(F_2)=0,
L_2(F_2)+L_3(F_3)=0.
```

The common vector `L_2(F_2)` lies in all three planes `U_i`. It is zero,
and injectivity of the three `L_i` gives `F_1=F_2=F_3=0`. Thus two
first-only arms give six independent scalar equations on the six
anchor coordinates. One first-only arm supported in a single anchor
removes its two-dimensional kernel. This latter operation has one
unused scalar equation; the pair-demand conclusion below loses nothing.

This proof uses the SAME evaluation on anchor 2 in both long pairs.
It does not replace shared-factor evaluations by unrelated matrices.

## 5. All e, exact conormal size and optimal remaining tagged demand

For `e=2b`, remove b disjoint packages of three anchors. If the last
package contains only one or two anchors, use one single-anchor arm
per anchor instead. Once all anchors have been removed, surplus arms
are arbitrary. Thus before saturation the exact remaining dimension is
`2v-6b=2v-3e`; after saturation it is zero.

For `e=2b+1`, first use the b three-anchor packages where possible. If
there are n>=2 anchors left, use the final arm on TWO remaining
anchors:

```
(b_1+b_2,c_1+c_2).
```

Choose their two evaluation image planes distinct. Its map
`(F_1,F_2) -> L_1(F_1)+L_2(F_2)` is onto A*, so its kernel is exactly
one-dimensional. Projection of this kernel into K_1 is injective:
if F_1=0 then injectivity of L_2 forces F_2=0. Therefore ONE designated
two-cross tagged pair on anchor1 injects that residual line. Give one
tagged pair to each of the other n-2 untouched anchors. The exact
remaining dimension is `1+2(n-2)=2n-3=2v-3e`, and the number of pairs
is `1+(n-2)=n-1=ceil((2n-3)/2)`.

If only one anchor remains, its single actual evaluation removes it;
if none remains, the extra arm is arbitrary. These are precisely the
saturation cases. Thus every e is handled with exact remaining
dimension `max(0,2v-3e)` and exactly w pairs. Complete removal requires
`ceil(2v/3)` arms. The same counts also follow from the elementary
two-arms-for-three-anchors plus one-arm-for-one-anchor construction,
but the two-anchor last arm avoids wasting a scalar equation.

Assign the previously designated tagged labels to the anchors where
the proof uses a pair. Each belongs to its five-probe base anchor set.
All pair maps use their own actual long factors and one shared u per
pair. Different groups of anchors have disjoint supports. Within the
one partially removed two-anchor package the injective projection
argument above supplies the requisite joint conclusion; independence
is not assumed from a sum of dimensions.

This is an actual specialization attaining both the dimension-count
lower bound and augmented full rank. Both rank properties persist on
the same nonempty open in the unrestricted actual factor-and-u space.
Thus the exact generic conormal dimension here does not require an
additional intersection with a general overmarked-rank theorem. Only
the local (6,7) anchor's sixth-probe fact from Section3 is used.

## 6. Improved donor criterion, including heterogeneous receivers

Split a first-dimensional space of size

```
a=3G+2D
```

into G triple receivers and D pair donors, where G,D are positive.
Let `3|m`. Choose positive `v_g` with `m>=6v_g` and own receiver counts
`m+v_g`. Choose donor counts and collision-pair counts

```
2<=p_l,       2p_l<=t_l<=m.
```

Set

```
r=sum_g(m+v_g)+sum_l t_l,
r0_g=m(m+2-2v_g)/3,
e_g=r-r0_g,
w_g=max(0,v_g-floor(3e_g/2)).
```

Suppose

```
e_g>=0                                           for each receiver,
r-t_l >= m(m-t_l)+p_l                           for each donor,
sum_l p_l >= sum_g w_g.
```

Then r actual original full tangent spaces span `(a,m,m)`. Proof: the
repeated-slope donor lemma makes every donor conormal zero. Assign w_g
disjoint actual donor pairs to receiver g. The theorem above injects
its local conormal, since its external count is exactly `E0_g+e_g`.
The existing localized donor collision transfer then supplies a common
nonzero parameter with full original rank.

The common-factor issue remains explicit. All common y,z labels are free
before the witness specialization; only donor first slopes are equated
inside their pairs. A receiver's external first-only equations do not
depend on donor first factors. Each local rank condition therefore pulls
back to a nonempty open of one irreducible common factor space, with
independent u_g,j variables. The finite intersection gives one actual
tuple. Different receiver witnesses need not share their chosen block
decompositions; each only proves nonemptiness of its pulled-back open.

For equal v_g=v, this improves the saved criterion by replacing
`sum p_l>=Gv` with `sum p_l>=G max(0,v-floor(3(r-r0)/2))`.
Writing `H=m^2-r`, `L=2m-2`, its new demand is also

```
w_g=ceil(max(0,3H-L(m+v_g))/2).
```

For example `(a,m,r)=(27,36,361)` may use `G=7,D=3,v_g=4`,
`t_l=27,p_l=7`. Then `e_g=1,w_g=3`, and the total donor supply21
meets the new demand21. The old demand28 fails for THIS allocation.
This illustrates reduced collision cost in a known covered format; it
does not claim a newly solved numerical rank or that every other older
allocation fails.

If r is the original expected ceiling `ceil(am^2/(a+2m-2))`, this is a
full original critical-rank witness, and parameter-dimension lower bounds
give equality for complex generic rank. A nonzero original N-square
tangent minor, N=am^2, has coordinate degree at most2N; grid
nonvanishing gives fixed factor arrays in `Fin(2N+1)` before forall T.
When r is larger it gives only that stated upper bound. The integer
hypotheses are still conditional and are NOT proved feasible for every
odd a,m. The full assigned parent remains open.

## 7. Verification and exact scope

`verify.py` uses an independent modular elimination and literal
Kronecker derivative construction. It freezes the first saved integral
anchor factors and uses those SAME integers modulo1009 and1013. It
checks local corank2, the genuine rank-two extra evaluation, tagged
injectivity, and three anchors sharing actual long factors. All six
ordered cross sectors are filled with actual probes and checked at
every prefix. It checks the original global baseline equations against
the six-dimensional block conormal, the actual two pooled probes and
their nonzero six-by-six response determinant. It also checks the full
unreduced pooled original matrix for the stated control if requested.
The odd-e control checks the actual one pooled arm on two anchors has
rank three, that the residual line projects injectively into either
anchor, and that one designated anchor tag kills it. With a third
untouched anchor, two tags plus that one pooled arm kill all six
original anchor coordinates.

The arbitrary-v,e proof is Sections2--5, not extrapolation from this
fixed three-anchor control. Arithmetic controls verify rounding and the
conditional donor example. No new active Lean theorem or official
submission is made in this note.
