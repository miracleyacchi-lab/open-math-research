# STATIONARY_FOURIER: checked interfaces and the missing producer

Paper-first, one item, strict long-third range. The immediate consumer is FORTYEIGHT §2 (and its OLD_CODE_GROWTH input). The verified arithmetic below covers \(a\ge10\), so covers \(a\ge48\) and the relevant \(25\le a\le47\) arithmetic; neither this note nor that Lean theorem extends the numerical result below \(a=10\). No compilation, artifact change to old modules, or claim of a new Lean proof is made here.

## 1. Already checked: integer allocation, not ranks

All three names belong to `RectangularH3.FortyEight.Mixed` in `StationaryFourierCapacity127.lean`. Use
\[
 L=a+b-2,\quad E=\left\lfloor\frac{abL}{L+c}\right\rfloor,\quad R=ab-E,\quad q=\lfloor E/b\rfloor.
\]
In Lean these are Nat calculations. Here and below predicates/types from checked modules are reproduced with their semantics; no proposed Lean code is marked as compiled.

| Theorem | Exact input and output |
|---|---|
| `stationary_fourier_capacity {a b c : ℕ}` | `10 ≤ a`, `a ≤ b`, `a+b-2<c`, `c<(a-1)*(b-1)`. Output `0<q ∧ ∃ xs : List ℕ, xs.sum=c ∧ (∀ e∈xs, 0<e ∧ e≤b ∧ Legal e ∧ (e*E/b)/e=q ∧ e*E/b<R) ∧ R≤(xs.map fun e => e*E/b).sum`. Here `Legal e` is `2*q+3≤a ∨ (e<b ∧ q*e≤b ∧ q+3≤a)`. |
| `fourier_count_critical {a b c : ℕ}` | Only `10≤a`, `a≤b`. Output `a*b - a*b*L/(L+c) = (a*b*c+(L+c)-1)/(L+c)`, with the floor side parsed as `a*b - (a*b*L/(L+c))`. |
| `stationary_fourier_critical_allocation {a b c : ℕ}` | Same inputs as capacity. Its `R` is now the explicit ceiling formula from the preceding row. Output `0<q ∧ ∃ xs loads : List ℕ, xs.sum=c ∧ loads.sum=R ∧ (∀ e∈xs, 0<e ∧ e≤b ∧ Legal e ∧ (e*E/b)/e=q ∧ e*E/b<R) ∧ List.Forall₂ (· ≤ ·) loads (xs.map fun e => e*E/b)`. Loads, unlike widths, may be zero. |

For the archived `expected a b c`/`deficit a b c` interface, a small adapter must rewrite \(a+b+c-2=L+c\) (with \(a\ge10\)), identify Nat ceiling notation with the explicit ceiling formula at the positive denominator, then use `fourier_count_critical`. Deficit is the complement of the same critical `expected`; do not choose an independent rank for each batch. This adapter is not evidence of geometric rank. The corrected estimate used is \(q(L+c)\le aL\), not the false \(q(L+c)\le ab\). Existing receipts show Lean and independent checker success for all three statements.

## 2. Missing producer: a single batch's genuine pure-arm rank

A useful proposed common-mark batch interface uses \(R\) ordered pair marks of sizes \(a,b\), a selected embedding \(I:\mathrm{Fin}\,t\hookrightarrow\mathrm{Fin}\,R\), and an \(e\)-dimensional code per selected label (not \(e\)-dimensional replacements for the pair marks). Assume
\[
  1\le e\le b,\quad 1\le t\le R,\quad t/e=q\ge1,\quad tb\le e E,
  \quad E=ab-R,
\]
where \(t/e\) denotes Nat division, and use either of the two first-axis alternatives `Legal e` above. In the common quotient by **all \(R\)** genuine pair radials, the \(\mathrm{Fin}\,t\)-sum of projected second arms with the selected \(e\)-coordinate codes must be injective. Equivalently exhibit a mark witness for independent columns consisting of:

* all \(eR\) radial columns, one copy in each of the \(e\) coordinates;
* each selected arm's \(b-1\) coded columns, using a coordinate complement to the span of its own \(y_i\).

For the second list, fix one pivot coordinate \(j_i\) with \(y_i(j_i)\ne0\), use the other standard basis vectors of the second factor, and multiply every resulting pure column by its scalar auxiliary code on each of the \(e\) slices. This gives a literal polynomial matrix on the joint parameter space, **not** a determinant of an abstract moving quotient. The pivot conditions and a nonzero maximal augmented column minor give a nonzero polynomial (multiply the individual certificate polynomials). Independence then forces the pure chart to be injective in the quotient and surjective onto its defined arm, because the missing second vector differs by a radial direction from a linear combination of those chart vectors. The converse used in building the witness is also elementary: an independent radial block plus independent images implies independence of augmented columns. The column convention `Fin b → Fin a → ℂ` matches the checked projected arms below.

Use the original proof's \(s=0\) chart on its own; it is not licensed to call the floor-word construction with \(s=0\). For \(0<s<e\), the word parameter \(d=\lfloor b(e-s)/e\rfloor\) satisfies \(1\le d<b\); \(e\le b\) rules out a zero denominator. The proof obligations are actual conic maps (wide and smaller first space), independent radial/arm lists at a common mark witness, and the homogeneous propagation on a finite cyclic necklace after Fourier diagonalization. Bounds on slopes and source/sink counts alone are not the rank assertion. The no-source/no-sink branch must record an invertible multiplier that is not identically one as a function of the chosen \(u\). In the smaller first-space chart the extra parameters depend on \(u\); the signed attachment of the two conics and the extra powers of \(u\) use the corrected paper audit. Delete virtual columns after the rank proof. If the construction gives more than \(R\) radials, remove only unselected radials: enough are unselected since \(t\le R\), and the independent list restricts to the surviving columns. This last operation keeps every selected label and its supported actual arms.

This is the main **unformalized** mathematical producer as of these inputs. The archived capacity module and `MixedContactStationary` do not construct its columns. The existing `Contact.Generic` principal-open machinery is compatible with the polynomial chart. Its `generic_surjective` concerns row-rank; one may apply it to the transpose using finite-matrix rank duality, or prove the column minor lemma directly. Do not claim an injection from that theorem without this comparison.

## 3. All batches and the exact checked consumer

Let \(R=\texttt{expected}\ a\ b\ c\), and use the checked `loads.sum=R` and `xs.sum=c` to split all label indices and all third-coordinate indices into consecutive blocks. For each block use the **capacity** \(t_e=\lfloor eE/b\rfloor\) in §2: \((t_e)/e=q>0\) supplies \(t_e>0\), \(\,t_eb\le eE\), and \(t_e<R\). Choose a superset of that many labels containing the block's load; discard other **arm** tests only, not any pair radials. Empty loads then impose no pure-arm requirement. Reserve one common full tuple of \(R\) pairs. Each block has its own auxiliary code coordinates but has a polynomial condition on the same affine space of all pairs and block codes; pull back and intersect by `RectangularH3.Contact.Generic.and` / `generic_forall`. This is justified even when the same pair label occurs in several test supersets: no separate witness is substituted for the same tuple. Concatenate the codes with zero entries in all other blocks. The sum map splits by blocks, so their injectivities imply full injectivity. Turn the resulting single full witness back into a principal open on all triple marks by the augmented-column test from §2. This last step is important: the block-supported marks lie on a specialization, not an open in the space of unrestricted third marks.

The target output, still not existing kernel-checked, is of exactly this shape:
```lean
Contact.Generic (fun z : Mixed.Marks (expected a b c) a b c → ℂ =>
  Function.Injective (Mixed.codedSecond z))
```
Here the parent namespace is `RectangularH3.FortyEight`; `Contact` resolves to `RectangularH3.Contact`. This output would support the actual FORTYEIGHT stationary exit, not `GridSpan` by itself. `Contact.Generic P` means there exists a nonzero MvPolynomial such that every one of its nonzero evaluations has property \(P\).

The checked `MixedContactStationary.lean` module (namespace `RectangularH3.FortyEight.Mixed`) defines:
```lean
allRadials (z : Marks r a b c → ℂ) : Submodule ℂ (PairSpace a b)
secondQuot z t := (allRadials z).mkQ.comp (pureSecondMap z t)
secondArm z t := LinearMap.range (secondQuot z t)
codedSecond (z : Marks r a b c → ℂ) :
  ((t : Fin r) → secondArm z t) →ₗ[ℂ]
    (Fin c → PairSpace a b ⧸ allRadials z)
```
The last map sends \((v_t)\) at \(k\) to \(\sum_t z(\mathrm{inr}(t,k))v_t\). `pureSecondMap` sends \(v\) to the ordered pair vector \((j,i)\mapsto v(j)x_t(i)\), hence it cannot be replaced by first arms. Only its **image** `secondArm` in the quotient is the direct-sum domain; raw velocities have unavoidable scaling kernels.

Already checked:
```lean
stationary_of_codedSecond (z : Marks r a b c → ℂ)
    (hcode : Function.Injective (codedSecond z))
    (u : Velocity r a b c → ℂ)
    (hu : ((rawJac r a b c).map (eval z)).mulVec u = 0)
    (hu1 : ∀ t, (fun i => u (t,.inl i)) ∈ span ℂ {xAt z t}) :
    ∀ t, (allRadials z).mkQ (actual z t u) = 0

first_witness_of_codedSecond (z : Marks r a b c → ℂ)
    (hcode : Function.Injective (codedSecond z))
    (u : Velocity r a b c → ℂ)
    (hu : ((rawJac r a b c).map (eval z)).mulVec u = 0)
    (hnonzero : ∃ i, (allRadials z).mkQ (actual z i u) ≠ 0) :
    ∃ t, (fun i => u (t,.inl i)) ∉ span ℂ {xAt z t}
```
The first theorem does **not** give \(u=0\) in the raw velocity space; only pair classes vanish. The second only gives existence of a nonstationary index for that relation, not nonstationarity of the same specified index as the pair witness. Reindex/symmetrize a single actual witness to use the next module. `jac_slice` is also checked: actual tangent plus third-velocity radial is the literal slice of `rawJac`.

## 4. FORTYEIGHT §2: exact compatibility and the remaining assumptions

Names in this paragraph outside `Mixed` belong to `RectangularH3.FortyEight`.

1. **Defect produces a pair witness.** `full_active28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c)` returns
   ```lean
   Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
     ∀ i, ∃ u ∈ jacKernel28 z, component28 z i u ∉ radialSpan28 z)
   ```
   `Marks` and `TripleMarks28` are the same ordered sum of \(\mathrm{Fin}(R)\times(\mathrm{Fin}(a)\oplus\mathrm{Fin}(b))\) and \(\mathrm{Fin}(R)\times\mathrm{Fin}(c)\). `Velocity` and `Vel28` are the same ordered product. Entrywise, `Mixed.rawJac` is `jac28`, with identical coefficient order, and `jacKernel28` membership is the evaluated matrix's mulVec zero. `Mixed.allRadials` is `radialSpan28` by the displayed actual raw pair coordinates \(y_{tj}x_{ti}\). `Mixed.actual` equals `component28 z t u` by unfolding `lift`, `component28`, `pairMap28` and the same pointwise formula \(y_{tj}u_{ti}+v_{tj}x_{ti}\). The necessary conversions are transparent or entrywise simp, not a swap of axes. The quotient-zero test is exactly membership in `radialSpan28`. Combine on the same triple placement with §3, generic maximum Jacobian rank, and generic independent radials (implies all first and second factors nonzero). Critical \(R\) is positive, so select one label for `hnonzero`.

2. **Nonstationary exact word.** `first_witness_of_codedSecond` yields an actual \(t\) at that placement. `orbit_kernel31 (z) (hr) (hm) (v) (hv)` yields `∃ w : KernelWord31 r a b c, eval z ∘ w = v ∧ WordSym31 w ∧ WordKer31 w`, with \(hr\) independence of all actual radials and \(hm\) maximal rank of `jac28`. `KernelWord31` has precisely the polynomial domain of `triple_select.w`. `moveTriples28`/`moveVel28` and `markAction`/`velAction` permute only the common label, so `WordSym31` is the required equivariance; evaluation at the chosen \(z\) provides the existential `hact`, including \(x_t\ne0\). `WordKer31` and `true_component28` give `hin` when the ambient preimage \(S\) is `trueSpace28`; the rank equality `hdim` still comes from the contact dimension construction. If using a prescribed conormal rather than the true sum space, use `Mixed.true_survives` only on the actual max-rank placement with `hR` (the pair tangent meets the radial span only in its own line), nonzero marks, and an actual conormal equation. It **takes** `hact`; it does not supply it. `transverse28` and `projected_room28` are the suitable genuine transversality inputs, subject to the linear-map identity in step 1.

3. **Use the checked selector, not an unconditional FORTYEIGHT theorem.** `Mixed.triple_select` expects `hab:a≤b`, `hbr:b≤r`, \(p+2\le a,\ p+2(k-1)<b,\ H+\rho\le p\,d+k\), injections of the full/singleton labels and the exact complementary rosters, the common polynomial word, `hw`, `hact`, common \(S\) and its `hdim`, `hin`, `hfull`, and literal ambient tangent membership `hT`. The `hfull` witness is a generic list of \(p d\) whole-plane lifts independent modulo the **full-only selected radials**, not independence modulo the larger quotient assumed by the pure-arm map. The output is labels outside `out`, and common generic \(H+\rho\) actual lifts in \(T_i\cap S\) independent modulo the selected full+single radials. For FORTYEIGHT §2 instantiate \(p=a-2\), \(d=m\), \(N=R-a+2-k\); \(m\le b-a\) and \(b\le N\) enter the previous genuine whole-plane and exposure arguments. The coded-arm result replaces only the source of `hact`. It does not prove the shared rank dimensions, selected lifts, outside full-spark, moving cost \(P_*=(H+\rho)w\), the product under correlated cuts, the scalar mixed exit, or H3. The `FortyEight.mixed_exit_scaled` theorem is a separate consequence of a successful `MixedTest` and the true growth inequalities.

**Separate downstream outputs.** The paper's dimension claim \(\nu+\sigma\le Rn_1\) uses a dimension count *after* removal of exactly two within-label scaling directions: raw nullity \(R(a+b+c)-(abc-\nu)=2R+\nu+\sigma\). If all first projective velocities vanish, `stationary_of_codedSecond` kills each projected pair, transversality and nonzero marks make both component velocities radial, and independent radials force the remaining third component to be the correcting radial scale. This is the injective map on the quotient of relations, not a direct result of the checked conditional lemma alone. Likewise the paper bound \(H\ge(E/b)(m-n_1)\) uses §2 **again**, with \(e=b,\ t=E,\ a\ge2q+3\), not arithmetic allocation. At the same actual pair marks, choose auxiliary \(b\)-codes for this test by fixing a witness code in a nonzero augmented polynomial and intersecting its pair-only principal open with the defect opens. The \(E\) selected intersections of dimension \(m-n_1\) then inject into \(b\) copies of \(S\) in the radial quotient. These code coordinates are auxiliary and do not replace the actual \(c\)-marks that define \(S\).

## 5. Minimal acyclic order by outputs

1. Reuse integer count/allocation and build the one-batch certificate independently of all contact or defect notation. Pure linear algebra, conic chart, cyclic propagation, and deletion form the substantially open work here.
2. Use all three above on a fixed critical format to produce the full `Contact.Generic … codedSecond` output; for the width-\(b\) lower bound reuse the single-batch form directly.
3. Combine with the previously checked, independent actual defect/radial/max-rank opens, then `first_witness_of_codedSecond` and `orbit_kernel31`. When using `true_survives`, call it only after the nonstationary word exists. Neither conormal rank nor the FORTYEIGHT exit is allowed as an assumption of steps 1–2.
4. Feed that word and separate full-plane data into `triple_select`. Continue with selected-radial relation/full-spark, outside motion and mixed-exit hypotheses as their own obligations.

The arrows are about logical dependencies, not a declaration that every archived source bundle is simultaneously importable. In particular the present verified `MixedContactStationary` imports `MixedContactProjective`, whose already checked `true_survives` is conditional on first activity; that source import creates no mathematical cycle. An independent lightweight coded-arm geometry layer may target the same definitions without making any stationary conclusion a hypothesis of the chart. The attached source hashes pin the checked interfaces and receipts; this map does not perform a new Lean check.
