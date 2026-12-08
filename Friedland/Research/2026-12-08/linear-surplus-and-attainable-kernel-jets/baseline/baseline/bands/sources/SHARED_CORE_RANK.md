# Exact shared-label core rank after independent scalar evaluations

2026-12-07. Paper-level linear-algebra theorem and a genuine infinite obstruction to naive dimension counting. No claim of new literature priority. This result concerns the local evaluation model defined below. Transfer from the correlated actual pure-head/tail parameters to the required jointly independent scalar evaluation rows is a separate, unproved step here. It is not a proof of the assigned Friedland parent.

## 1. Definitions

Work over an algebraically closed field of characteristic zero. Let `D` be a vector space of dimension `U`, and let `J_1,...,J_k` be fixed subspaces of `D`. Let `a>=1` be the number of scalar first-axis coordinates (in the paired model, `a=2s`). Choose independently generic vectors `x_l in F^a`. Inside `V=F^a tensor D = direct_sum_{j=1}^a D_j`, define the shared core row space

`K = sum_{l=1}^k x_l tensor J_l`.

For a coordinate subset `I`, let `pi_I:V -> direct_sum_{j in I} D_j` be projection, and put `M_I=dim pi_I(K)`. For generic `x_l`, this depends only on `p=|I|`; denote the common value by `M_p`. All finitely many projection ranks are simultaneously generic on a nonempty Zariski open subset. Set `M_0=0` and `M_a=dim K`.

In each coordinate `j`, independently choose `C_j` generic vectors from a fixed irreducible algebraic family that spans `D`. Add these as scalar-only row vectors in `D_j`. The family need not be dense in `D` or provide arbitrary Grassmannian kernels. In the tensor application it is the family of all rank-one product classes in the matrix quotient `D`. We may cap `C_j` at `U`, since generic `U` such rows span `D`; set `R_j=U-min(C_j,U)`.

## 2. Exact projection-rank criterion

The generic remaining dimension after all these rows is exactly

`delta_local = max_{I subset [a]} (sum_{j in I} R_j - M_I)`.

In particular, for generic shared first factors, arrange the residual integers in descending order `R_(1)>=...>=R_(a)`. Then

`delta_local = max_{0<=p<=a} (sum_{j=1}^p R_(j) - M_p)`.       (1)

The empty subset contributes zero. Thus full local rank is equivalent to every projected capacity inequality in (1). This includes the actual shared-column correlations through the ranks `M_I`; it does not replace them by structural matching counts.

### Proof of the selection lemma used in (1)

For subspaces `E_1,...,E_a` of a vector space, choose `c_j` independently generic vectors from `E_j`. The maximal/generic rank of all selected vectors is

`min_{J subset [a]} (sum_{j notin J} c_j + dim(sum_{j in J} E_j))`.       (2)

One can view each of the `c_j` requested vectors as a slot carrying the allowed subspace `E_j`. For `n` slots, the vector-space Hall condition is that every set of slots `S` satisfies `dim(sum_{i in S} E_i)>=|S|`. A self-contained induction proves sufficiency. If a proper nonempty subset is tight, choose representatives for it, pass to the quotient by its span, and apply induction to the remaining slots; all quotient Hall inequalities follow from those for the union with the tight subset. If no proper nonempty subset is tight, choose any nonzero vector in the last slot, quotient by its line, and apply induction to the others: every proper inequality had at least one unit of slack. The single-slot case is immediate.

For maximum rank, let `d=max_S(|S|-dim sum_{i in S}E_i)`, also allowing the empty set. Add a common auxiliary `d`-dimensional space to every slot. The Hall condition now holds, so there are `n` independent representatives in the enlarged space. Their projections span at least `n-d` dimensions in the original space. The reverse bound is immediate from any subset `S`, proving (2). In a minimizing subset, either all or none of the repeated slots of each group may be taken, yielding the displayed grouped formula.

If each allowed row is selected from a spanning algebraic family rather than all of `E_j`, the same maximal rank is attainable: expand each vector in a successful minor as a finite linear combination of family members. Multilinearity of the determinant implies at least one term is nonzero. Independent parameter choices then attain the same rank generically. This is why rank-one evaluations suffice; no arbitrary residual-plane hypothesis is used.

### Proof of (1)

Pass to `Q=V/K`, of dimension `aU-M_a`. Let `E_j` be the image of the coordinate subspace `D_j` in `Q`. For any coordinate subset `J`,

`dim sum_{j in J} E_j = |J|U - dim(K intersect direct_sum_{j in J}D_j)`

`= |J|U - M_a + M_{J^c}`.

Apply (2) and subtract the resulting rank from `aU-M_a`. Relabel `I=J^c` to obtain (1).

## 3. Balanced scalar rows: a closed exact formula

The projection-rank sequence is nondecreasing and concave:

`2 M_p >= M_(p-1)+M_(p+1)` for `1<=p<a`.             (3)

Indeed projection ranks are ranks of the sums of the corresponding coordinate dual spaces restricted to `K`, hence form a submodular set function. Choose two `p`-element subsets whose intersection has size `p-1` and union size `p+1`. Generic first-factor symmetry makes their ranks depend only on cardinality and gives (3).

Consequently, if every coordinate receives the same number `C` of scalar rows and `R=[U-C]_+`, then

`delta_local = [a R - M_a]_+`.                       (4)

Proof: `pR-M_p` is a convex integer sequence, so its maximum occurs at an endpoint `p=0` or `p=a`. Equivalently concavity gives `M_p >= (p/a) M_a`, sufficient for the zero case, and convexity gives the exact positive value.

If `a>=k`, the generic vectors `x_1,...,x_k` are linearly independent, so

`M_a=sum_l dim J_l`.

Thus (4) becomes the completely explicit theorem

`delta_local = [a [U-C]_+ - sum_l dim J_l]_+`.         (5)

This proves genuine shared-label transversality for this local model, even though a single core label contributes to many scalar coordinates. It applies to arbitrary subspaces `J_l`; their mutual positions do not affect (5).

### Unequal residual counts bounded by one label dimension

Assume `a>=k` and every `J_l` has the same dimension `J`. If the residual counts satisfy `0<=R_j<=J` for every coordinate, then the balanced hypothesis can be dropped:

`delta_local = [sum_j R_j - kJ]_+`.                  (5a)

For `p<=k`, generic projection has rank at least `pJ`: specialize the first `p` mixed vectors to distinct coordinate vectors and use the corresponding direct sum of `J_l` to witness a minor. Equivalently this follows from concavity between `M_0=0` and `M_k=kJ`. Therefore the subset terms with `p<=k` are nonpositive. For `p>=k`, the projected mixed vectors remain linearly independent, so `M_p=kJ`; since all `R_j>=0`, the largest term is the full-coordinate term. This proves (5a).

Thus a shared label may cover different coordinate residuals without an individual owner restriction, and arbitrary unequal row quotas are allowed whenever each coordinate retains at most `J` dimensions. The independently chosen scalar-evaluation hypothesis is still indispensable.

## 4. Matrix-core specialization

Let `h>=2`, `0<=k<=h^2`, `P>=0`, and take `k` generic marked products `y_l tensor z_l` and `P` further common generic products in `M_h`. Let `E` be their span and `D=M_h/E`, so `U=[h^2-k-P]_+`. For each marked label let

`J_l = image(M_l -> D)`, where `M_l=F^h tensor z_l + y_l tensor F^h`.

For `k>0`, every `J_l` has dimension

`J=min(U,2h-2)`.

The tangent `M_l` has dimension `2h-1`, contains its own marked product, and the other `k+P-1` generic products have independent images in its quotient until saturation. A nonzero-minor argument gives simultaneous genericity for all labels.

Therefore, if `a>=k`, the exact balanced shared-core formula is

`delta_local = [a [U-C]_+ - k min(U,2h-2)]_+`.        (6)

Writing each pair of components as `alpha_il(1,lambda_il)` with independently generic nonzero amplitudes and slopes parametrizes a dense open subset of the generic first-factor vectors used here.

More generally, (5a) gives `delta_local=[sum_j R_j-k min(U,2h-2)]_+` whenever every `R_j<=min(U,2h-2)`, even when the scalar counts are unequal.

For `a=2s`, this says that independent balanced scalar evaluation rows and shared mixed core arms have no additional deficit beyond the total dimension count. No label-by-pair ownership is imposed. Formula (6) is a theorem about actual rank-one evaluation families on the fixed matrix quotient, not a claim that the prior head construction jointly realizes these independently chosen rows.

Some projection ranks needed in the unbalanced formula are also exact:

- `M_1=min(U,k(2h-k-1))` if `k<=h`, and `M_1=U` if `k>=h`.
- `M_p=k min(U,2h-2)` for every `p>=k`.
- `M_2=min(U,2h-2)` for `k=1`; for `k>=2`, the previously recorded multiple-owner two-scalar lemma gives `M_2=min(2U,2k(h-1))`. This entry uses that separately audited lemma.
- If `U<=2h-2`, every `J_l=D`, so all projection ranks are `M_p=min(p,k)U`.

The remaining intermediate ranks `3<=p<k` cannot generally be replaced by their naive dimension bounds.

## 5. Genuine infinite obstruction to naive shared-core Hall counting

Let `h=2q+1>=3`, `k=3q+1=(3h-1)/2`, `P=0`, and project to three scalar components. The resulting full radial-plus-core system is exactly the ordinary tangent matrix for `k` points on `C^3 tensor C^h tensor C^h`. Its first-axis radial rows have rank `3k`, so its full tangent rank is `3k+M_3`.

Strassen's classical deficient odd-square family gives a hypersurface at this rank; hence

`M_3=3(h^2-k)-1=3U-1`,

while the naive dimension count gives

`min(3U,2k(h-1))=3U`.

Thus there is a genuine one-dimensional cancellation invisible to structural Hall matching. The smallest instance has `(h,k)=(3,4)`, `U=5`, full tangent rank `26` instead of `27`, and shared core rank `14` instead of `15`. This same three-coordinate projection occurs in a larger first-axis shared core. The general criterion (1) detects it; a total-dimension criterion for arbitrary unbalanced residuals can miss it.

Primary source: Friedland, arXiv:0805.3777, equation (5.4), and Bruzda–Friedland–Zyczkowski, arXiv:1912.06854v4, section 4.4 (the hypersurface statement immediately after Conjecture 4.12). They attribute it to Strassen1983. The original paper's publisher record is DOI 10.1016/0024-3795(83)80041-X. This is a known obstruction being used to test the new shared-core formulation, not a new defect or a counterexample to Friedland's conjecture.

## 6. Scope and unresolved actual transfer

The prior dynamic-pole proof makes its limit block diagonal by pairs. It proves per-pair independent rank-one evaluation witnesses on a common head/tail space, not simultaneous joint independence of all scalar evaluation families required in (1)–(6). The generic mixed first factors used here also need to survive any head-pole normalization. Replacing those hypotheses by separate per-pair nonempty open statements is invalid for a coupled core.

Accordingly this is a completed local shared-core rank theorem and exact reduction, with a precise remaining transfer problem. It does not yet extend the list of assigned formats proved by the earlier construction.

## 7. Executed verification

`verify_shared_core.py` builds literal marked products, quotients by their radial span, forms the coupled mixed-core rows, and adds actual independent scalar rank-one evaluations. No random Grassmannian kernels are substituted. Across primes 1009 and 1013, 1024 exact local checks succeeded: 784 balanced and 240 unbalanced. All used the first attempt, with zero retries. All coordinate-subset projection ranks were computed in each tested configuration; the unbalanced test uses the full subset criterion, and the balanced test uses (4).

The concrete Strassen controls produce a 24-by-15 reduced core matrix of exact rank 14, while its nonzero-entry support has a matching of size 15, in both primes. Exact factors, radial nullspace basis, matrix entries and a full column matching are in `hall_counterexample_1009.json` and `hall_counterexample_1013.json`. The characteristic-zero rank deficiency follows from the classical hypersurface theorem; modular checks alone do not prove an upper rank bound in characteristic zero.

`check_shared_core.py` also tested 570 small cases with `k<=h` against the candidate `M_p=min(pU,kU,2k(h-1))` for `p>=2` (and the proved scalar projection formula at p=1), without finding a counterexample. This candidate has NOT been proved in its intermediate range and is not used in any conclusion. It fails for `k>h`, as the six literal odd-square controls h=3,5,7 over both primes demonstrate.

Reproduce from this directory with NumPy installed:

```sh
OPENBLAS_NUM_THREADS=1 python3 verify_shared_core.py
OPENBLAS_NUM_THREADS=1 python3 check_shared_core.py
```

The first output includes `ALL_SHARED_CORE_LOCAL_CHECKS_PASS`. The shared model and obstruction are paper results; tests provide implementation checks and explicit finite examples. No Lean, official checker, original full Jacobian, or actual global strip-transfer verification was executed by this reviewer.
