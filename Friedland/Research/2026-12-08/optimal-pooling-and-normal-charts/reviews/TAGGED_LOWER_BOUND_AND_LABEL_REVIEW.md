# Independent audit: conormal lower bound and designated external labels

2026-12-08 JST. Reviewer: history-audit agent. Scope: exactly the two
questions below, with no new numerical experiment.

Reviewed final source:
`/workspace/scratch/811277683bbe/extra_arm_repair/PROOF.md`, SHA-256
`2eb3529bc56a5de2735d036b3382444891bd46cb4374856a3f03c31658040525`.
The frozen tagged predecessor is
`extra_arm_repair/sources/TAGGED_TRIPLE_RECEIVER.md`; its exact hash is
recorded in `extra_arm_repair/SOURCE_MANIFEST.json`.

**Conclusion: both claims are valid at their stated scope. No blocking
gap or additional hypothesis was found.**

## 1. The lower bound is universal, not an anchor assumption

For dimensions `(3,m,m)`, a full original derivative image at one point is

```
A tensor y tensor z + x tensor B tensor z + x tensor y tensor C.
```

When x,y,z are all nonzero, its dimension is exactly `3+m+m-2=2m+1`:
the three summands share the radial line and otherwise have independent
quotient directions. In particular its dimension is at most2m+1.
If a factor is zero, direct inspection of the same three terms gives
dimension at most one of3,m,m, or zero, so the same upper bound still
holds. This concerns the literal derivative image; it does not identify
it with a larger Zariski tangent space at the cone vertex.

An external first-only arm has image `A tensor y tensor z`, of dimension
at most3. Therefore, for ANY actual choice of all factors, the span of t
own full derivative images and E external arms has dimension at most

```
t(2m+1)+3E.
```

No independence of these constraints, no generic rank formula for the
own tangents, and no block construction is needed for this inequality.
With the theorem's exact definitions `t=m+v` and
`E=E0+e`, direct substitution gives

```
t(2m+1)+3E0=3m^2-2v.
```

Thus its conormal K always satisfies

```
dim K >= max(0,2v-3e).
```

The new actual anchor construction attains this lower bound. For even e,
every two added arms remove three two-dimensional anchor kernels. For
odd e before saturation, the last actual arm on two anchors is rank3,
leaving a one-dimensional kernel; the other untouched anchors contribute
their literal independent two-dimensional sectors. Saturated cases give
zero. Hence a single specialization attains the universal lower bound,
and rank openness gives the same exact dimension generically.

The general overmarked triple theorem is consequently not being used
as an unproved assertion of total generic independence in this deduction.
Its local `(m,t,E)=(6,7,6)` consequence is used separately in Section3
to establish one anchor's extra-evaluation injection; the proof and the
frozen dependency identify that role accurately.

Finally each designated pair supplies just two scalar linear functionals
on K, even though they share u. Therefore every such interface needs
at least `ceil(max(0,2v-3e)/2)` pairs. The attained number is exactly
this bound. Optimality is for this specified scalar-tag interface; it
does not claim optimality over all possible tangent constructions.

## 2. Arbitrary designated labels may include nominally extra labels

The theorem specifies `E0+e` external labels and any w pairwise disjoint
pairs among them. It does NOT fix their factors to a preceding numerical
witness, nor impose an immutable distinction between base and extra
labels. Every one of these labels contributes the same type of
first-only arm. Permuting external labels preserves both the statement
and its unrestricted parameter space.

Since `w<=v` and `E0>=2v`, choose an E0-element subset of the external
labels containing all2w designated labels. Use this subset as the base
arms in the construction. Its complement consists of e labels used for
the pooled arms. This remains possible if some designated labels were
originally described informally as newly added: relabeling merely changes
which labels the proof uses as its base. It neither identifies distinct
labels nor copies one label into two different roles. For completeness,
`E0>=2v` follows directly from `m>=6v`: E0 is increasing in m on that
range, and at m=6v its value is `8v^2-3v>=2v`.

Give each designated pair to the five-probe base set of its assigned
anchor. The two cross tensors use exactly those labels' actual long
factors. They use the same u within each pair. The pooled extra labels
are separate actual points, although their local components deliberately
reuse the evaluation `(b_i,c_i)` on a common anchor. That reuse is the
explicit equation underlying the pooled proof, not an incompatible
independence assumption.

In the donor application, designated labels are actual donor points.
Their first factors have the required repeated slopes, but those first
factors do not occur in a receiver's external first-only equations.
Their long pairs remain unrestricted common parameters. Thus the
receiver condition pulls back to a nonempty open of the shared
parameter space while the donor first-factor equalities are retained.
Different receivers can use different internal choices of a base-label
subset and different block witness specializations: these are devices
to prove nonemptiness of their rank opens, not simultaneous prescribed
block constraints. The finite intersection is taken in the common
unrestricted long-factor space, so no additional label-compatibility
condition is needed.

This reasoning would NOT justify a stronger assertion for arbitrary
already fixed exceptional base factors or a prescribed rigid partition
of external labels into the old block witness and the added arms. No
such stronger quantifier appears in the reviewed theorem.
