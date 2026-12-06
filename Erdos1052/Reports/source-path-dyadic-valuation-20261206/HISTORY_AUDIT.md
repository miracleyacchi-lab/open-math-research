# Historical audit for bounded-X binary escape and low-leaf ancestor orders

2026-12-06 JST. Reference main `ccd4855cae550cb595ef58a4bf8912323f249b6a`. Target remains the original H2, including even five exponents. This is a targeted primary-source audit, not a claim to have read every file or re-proved the entire current ledger.

## 1. Principal findings

The following tempting contributions are already established and should be cited rather than recounted as new:

| Item | Existing primary result | Remaining gap |
|---|---|---|
| Arbitrary label-cutoff abundance tail | Exact smooth-grid tail; at five charge \(K\), reciprocal tail above \(2^b\) is at most \(2(\pi(b)+K+2)/2^b\) | This bounds real mass, not total own charge or supplier heights |
| Complete-prefix next event | Every fixed actual complete prefix has an effective finite cutoff for another critical vertex when an exponent is large | No termination of the iteration |
| Diagonal compactness | Stabilized prefixes yield an infinite successor-closed limit with critical vertices arbitrarily high | Does not exclude infinite critical supports |
| Source count | A bound on all binary vertices alone bounds \(a\); all five vertices alone bounds \(e\) | Root/leaf counts are different; source count itself is unbounded in the hypothetical escape |
| Single ray | Every prime ray with arbitrary integer multipliers has irrational normalized limit and abundance | Products of several rays may be rational |
| Finite-leaf rational limit | At least two infinite connected components, explicitly stated in the original ray report | Components may merge at moving ancestors in finite hosts |
| Stable source cores | At bounded \(X\), finite core or dyadic escape; coprime escaping exponent tails can be extracted | Residual descendants can overlap across sources/solutions |
| Low-leaf hull | Large source exponents are recovered from low-leaf ancestor order indices, up to the classified binary extension | No uniform bound on the ancestor orders |
| Full/packet cofactor | Whole exponent or cyclotomic core index bounded in terms of actual path cofactor and sometimes rank | No upper bound on that cofactor |

The companion `LIMIT_SUPPLIERS.md` gives the precise three-way classification for a fixed limit vertex: stable source core; infinite fixed ancestry; finite fixed ancestry with an ordinary parent escaping to infinity. It also isolates the integer loss \(\kappa\) of five charge and the necessary height/sibling-product cost of an escaping attachment. The three-way statement is about each fixed vertex, not three disjoint global shapes of a limit.

## 2. Primary audit: critical resolution

File: [CRITICAL_RESOLUTION.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Research/2026-11-30/critical-resolution/CRITICAL_RESOLUTION.md), blob `c701ece27f475ba221771e22ca490eeb8a5d7bbb`.

The complete-prefix hypothesis is essential. A root of a low prefix is a vertex with no parent in that prefix; it need not be a true source root. The original proof explicitly warns against identifying these two notions. It enumerates all allowed pure multiplier-2 extensions from the visible roots, derives a positive discrete abundance gap, and uses the existing arbitrary-subset tail to force a new critical vertex in a finite interval.

The infinite-limit consequence is already explicit in §4. Critical status is fixed by the vertex's ordinary children, so a moving supplier above the cutoff does not change it. The result does not say that the infinite limiting support is rooted at true source roots, nor that an actual source has bounded depth.

## 3. Primary audit: source-count Matveev bound

File: [source-count README](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Research/2026-12-01/source-count-matveev/README.md), blob `0f38a768ede5f3cd0bdc607533ec8a12b9633991`.

For \(N_2=|D_2|\), \(N_5=|D_5|\), the source-specific theorem proves

\[
N_2\le N_0\Longrightarrow
a<2^{128(N_0+1)(1+\operatorname{bitlength}(N_0+1))},
\]

and the same bound for \(e\) from \(N_5\le N_0\). It applies to both parities. The positive linear form is \(T/F_j-1\), so nonvanishing comes from the exact source correction, not an assumed irrationality. The proof's height bound, next-prime recurrence, and conversion to the displayed exponent bound were checked against the text.

The new analysis must not replace the number of all vertices by the number of roots or leaves. The theorem forces vertex counts to grow along an exponent escape; it does not bound them. Its analytic input is Matveev, cited by the original report. That external theorem was not re-proved in this audit.

## 4. Primary audit: cyclotomic core and path cofactors

Files:

- [cyclotomic-core ceilings](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Reports/cyclotomic-core-ceilings-20261206/PROOF.md), blob `0d0caf72e3b04d0d1e10af5fdd71bd3e05cde04e`.
- [grouped path cofactors](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Reports/grouped-path-cofactor-20261206/PROOF.md), blob `bc1cf1f2b2574b8113d54d5fdc1c4d97ad7da808`.
- [path-cofactor quotients](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Reports/path-cofactor-quotients-20261206/PROOF.md), blob `d50a4b747536bba471ed2a50f2b6ee1443ec481f`.

For \(Q=\Phi_{2R}(\beta^m)\), a genuine root-to-leaf path beginning at \(p_0\mid Q\) has initial cofactor \(C=Q/p_0\) and final cofactor

\[
D=C\prod_i\gamma^{c_i}J_i,
\]

where \(J_i\) are ordinary sibling products. These factors are indispensable: \(D\) includes other source roots or packet roots, not only the side products along the chosen path.

The grouped theorem gives \(m\le4D^2\) on the binary side. The later core theorem bounds the next missing prime axis in terms of \(D\) and the preceding cyclotomic core, handling both omission parities. Fixed \(D\) and fixed rank then bound the whole primitive index. At fixed \(X\), earlier divisor packing bounds the rank, so an unbounded \(a\) requires an unbounded cofactor even on a maximizing path of the top primitive packet.

This is a necessary growth statement. The identity

\[
D\le2^{H_{\rm off}}5^X
\]

does not help unless the off-path own charge is controlled. A low leaf alone bounds neither \(D\) nor that omitted charge. Bounds on the full-source cofactor also cannot silently be applied to one ordinary source root with all other source factors removed.

## 5. Primary audit: stable roots, repeated subtrees, and rays

The stable-core proof was read in full and saved unchanged as `ancestor_history_stable_source_cores_original.md`; its local Git blob was independently matched to `be7e7f6585e43989c027c27a02ad9328917d2ec1`.

The [two-path witness proof](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Reports/two-path-witness-20261205/PROOF.md), blob `fc319982266a23fc49a34201018c1bc1c04f5985`, supplies an effective rational gap for one arbitrary prime path plus a finite prefix. It already forces repeated low-leaf pairs in high-index bounded-charge packets.

The [shared-frontier proof](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Reports/shared-frontier-ray-gap-20261205/PROOF.md), blob `79cbb39d346803f074777d37a10275bf7c46b122`, strengthens this to fixed pairs of bounded incomparable vertices with their complete intrinsic subtrees. At bounded \(X\), after removal of the finite stable core, such vertices are ordinary internal vertices in every sufficiently late host. The original explicitly does not assert that their parents coincide between hosts. Repeated witnesses in separate height windows need not be mutually incomparable across those windows.

The [original unrestricted-ray proof](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md), blob `a1a10db15bbd25d4c8230ed0fe81f08b15b26b96`, already states and proves:

- arbitrary prime-ray irrationality without a multiplier alphabet restriction;
- impossibility of a finite support plus one infinite ray at a rational abundance target;
- at least two infinite components in a finite-leaf rational-product limit;
- finiteness under a bounded number of vertices outside a longest chain.

These four results must not be counted anew. The positive proper-product and scaled-extension results in the later shared-frontier report additionally assume **nested actual supports with bounded leaves**. Arbitrary membership convergence does not supply that nesting or the exact finite endpoint product identities used there.

## 6. Overlap audit for the root researcher's new path-valuation candidate

The candidate starts at a fixed odd label \(q\ge3\) and follows

\[
p_i=2^{h_i}C_i p_{i-1}-1,\qquad h_i\ge1,\quad C_i\text{ positive odd}.
\]

Its proposed inequality controls \(v_2(p_m-1)\) using only \(q,m\) and the weighted odd side products \(\prod C_i^i\); the strengthened recursion computes the exact maximum over all integer height assignments. The main researcher supplies its proof.

Targeted ledger searches and relevant primary comparisons did not find this exact single-path recursion or its weighted odd-side-product bound. This is not an archive-wide or literature-wide priority conclusion. Closest reviewed results are:

| Existing result | Difference from the candidate |
|---|---|
| `two-sign-frontier` positive cut bound \(v_2(p_v-1)\le H_I+\lceil\log_2(5)(W-W_U)\rceil\) | Requires an actual complete subsource and an allowed cut, with protected-three conditions when the direct five factor is absent; measures the whole incomparable forest |
| `unit-core-frontier` shallow-minimum Mersenne-leaf bound | Restricts the internal unit-core shape and the depth of the least leaf exponent; ledger-level comparison only in this audit |
| `weighted-order-mass` | Bounds global logarithmic root mass and gives sparse primitive-order families; it does not give an exact dyadic endpoint maximum along a fixed path |
| `unit-signature` | Uses complete source equations, ESS signatures and fixed attachment patterns; gives completion counts rather than this local valuation recursion |
| `path-cofactor` and `cyclotomic-core` | Include the source/packet cofactor \(Q/p_0\) and control whole indices; the candidate omits that cofactor but controls only the dyadic part of the ancestor order |

The exact-max statement must be formulated over the odd-integer recurrence, without primality imposed on every intermediate label. For actual prime paths it is an upper bound and an equality test. The maximizing recurrence can produce a composite: \(q=7,m=2,C_1=C_2=1\) gives the algebraic maximizing path \(7\to13\to25\), whereas \(7\to13\to103\) is a genuine prime path with a smaller endpoint valuation. Thus attainment in the prime family is not automatic.

For a true binary source root \(p\mid2^a+1\), exact multiplicative order implies \(v_2(p-1)\ge v_2(a)+1\). In the high-dyadic regime \(v_2(a)\ge3\), the already used quadratic-reciprocity argument strengthens this to \(v_2(p-1)\ge v_2(a)+2\). The candidate can therefore force depth or ordinary side products to grow in a high-dyadic escape. It does not bound the odd part of the source order when \(v_2(a)\) is fixed.

## 7. Read scope and remaining work

Nine directly relevant primary reports were read for the main audit: critical resolution, source count, cyclotomic core, stable source cores, two-path witnesses, shared frontier, grouped path cofactors, path-cofactor quotients, and unrestricted ray irrationality. Three further primaries were inspected for the new path-valuation overlap: weighted-order-mass, unit-signature, and two-sign-frontier. Relevant ranges and search hits in the original local ledger were compared; no claim is made that the full latest ledger or every archived primary was read in this turn.

The original H2 file and all external analytic papers were not newly re-fetched here; the H2 parity boundary is inherited from the earlier exact-type audit and retained by the read primaries. Previous scripts and Lean builds were not re-run. The results here are a primary-text audit and elementary mathematical deductions, not new computational evidence of H2 solutions.

The decisive remaining gap is an actual arithmetic exclusion of the limiting mechanisms: repeated fixed residual subtrees with changing large suppliers, multiple prime rays, infinitely many pure leaves, and unbounded path side/cofactor resources. Neither compactness, local next-event resolution, nor the existing cofactor lower bounds exclude these mechanisms without an additional upper bound or a contradiction from source arithmetic.
