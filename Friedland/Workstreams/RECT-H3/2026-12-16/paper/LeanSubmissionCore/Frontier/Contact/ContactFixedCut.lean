import ContactPrefix

namespace RectangularH3.Contact
open Module
variable {K V A B : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype A] [Fintype B] [Infinite K]

/-- CROSS_COST §3 multi-product projection: a single list of u products
has full u-dimensional image, its span is disjoint from every S+T_i,
and it cuts all recorded conormals by the expected dimensions. -/
theorem fixed_cut_geometry {I J : Type*} [Fintype I] [Fintype J]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (U : I → Submodule K V) (F : J → Submodule K (Module.Dual K V)) (n : ℕ)
    (hd : ∀ i, finrank K (U i) + n ≤ finrank K V) (hn : n ≤ finrank K V) :
    ∃ s : List (A ⊕ B → K), s.length = n ∧
      let l := s.map (Q ∘ freshProduct)
      let B₀ := prefixSpan (K := K) l
      finrank K B₀ = n ∧ (∀ i, Disjoint (U i) B₀) ∧
      ∀ j, finrank K (cutList (F j) l) = finrank K (F j) - n := by
  classical
  let q : (A ⊕ B → K) → V := Q ∘ freshProduct
  let U' : Unit ⊕ I → Submodule K V := Sum.elim (fun _ => ⊥) U
  let P (l : List (A ⊕ B → K)) (z : A ⊕ B → K) :=
    l.length < n → ∀ i, q z ∉ U' i ⊔ prefixSpan (l.map q)
  have hp (l) : Generic (P l) := by
    by_cases hl : l.length < n
    · have ht (i : Unit ⊕ I) : U' i ⊔ prefixSpan (l.map q) ≠ ⊤ := by
        apply prefix_sum_proper _ _ n _ (by simpa using hl)
        cases i with
        | inl i =>
          change finrank K ↥(⊥ : Submodule K V) + n ≤ finrank K V
          rw [finrank_bot,zero_add]
          exact hn
        | inr i => exact hd i
      exact (generic_fresh_avoid Q hQ _ ht).mono (fun _ h _ => h)
    · exact ⟨1,one_ne_zero,fun _ _ h => False.elim (hl h)⟩
  obtain ⟨s,hs,hchoices,hcuts⟩ := repeated_conormal_cut Q hQ P hp [] F n
  have ht := prefix_tests U (s.map q) (by
    intro j
    have hj : j.val < s.length := by simpa using j.isLt
    have hjn : ([] ++ s.take j.val).length < n := by simpa [List.length_take,hj.le,hs] using hj
    have hh := hchoices ⟨j.val,hj⟩ hjn
    exact ⟨by simpa [U',q,← List.map_take] using hh (.inl ()),
      fun i => by simpa [U',q,← List.map_take] using hh (.inr i)⟩)
  refine ⟨s,hs,?_,ht.2,hcuts⟩
  simpa [q,hs] using ht.1

#print axioms fixed_cut_geometry

/-- The actual geometric conclusion used in the projection count:
quotient by the whole fresh span, recover the marked intersections and
the moving contact space, and retain the exact simultaneous cuts. -/
theorem crossCost_fixed_projection {I J : Type*} [Fintype I] [Fintype J]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (S : Submodule K V) (T : I → Submodule K V)
    (F : J → Submodule K (Module.Dual K V)) (n : ℕ)
    (hd : ∀ i, finrank K ↥(S ⊔ T i) + n ≤ finrank K V) (hn : n ≤ finrank K V)
    (hc : Finset.univ.sup (fun i => S ⊓ T i) = S) :
    ∃ s : List (A ⊕ B → K), s.length = n ∧
      let l := s.map (Q ∘ freshProduct)
      let B₀ := prefixSpan (K := K) l
      let π := B₀.mkQ
      finrank K B₀ = n ∧
      (∀ i, Function.Injective (π.comp (S ⊔ T i).subtype)) ∧
      Finset.univ.sup (fun i => (S.map π).comap π ⊓ T i) = S ∧
      ∀ j, finrank K (cutList (F j) l) = finrank K (F j) - n := by
  obtain ⟨s,hs,hdim,hdis,hcuts⟩ := fixed_cut_geometry Q hQ (fun i => S ⊔ T i) F n hd hn
  let B₀ := prefixSpan (K := K) (s.map (Q ∘ freshProduct))
  have hi (i) : Function.Injective (B₀.mkQ.comp (S ⊔ T i).subtype) := by
    intro x y he
    apply Subtype.ext
    have hk : x.val - y.val ∈ B₀ := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change B₀.mkQ (x.val - y.val) = 0
      rw [map_sub,sub_eq_zero]
      exact he
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp (hdis i)) _
      ((S ⊔ T i).sub_mem x.property y.property) hk)
  exact ⟨s,hs,hdim,hi,recover_contact_space B₀.mkQ S T hi hc,hcuts⟩

#print axioms crossCost_fixed_projection
end RectangularH3.Contact
