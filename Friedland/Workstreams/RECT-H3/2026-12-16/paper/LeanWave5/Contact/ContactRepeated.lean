import ContactFreshDual

namespace RectangularH3.Contact
open Module
variable {K A B V : Type*} [Field K] [Fintype A] [Fintype B]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def dualEvaluation (v : V) : Module.Dual K V →ₗ[K] K where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev cutSpace (v : V) (S : Submodule K (Module.Dual K V)) :=
  S ⊓ LinearMap.ker (dualEvaluation v)

def cutEquiv (S : Submodule K (Module.Dual K V)) (v : V) :
    cutSpace v S ≃ₗ[K] LinearMap.ker (conormalEval S v) where
  toFun f := ⟨⟨f.val, f.property.1⟩, f.property.2⟩
  invFun f := ⟨f.val.val, ⟨f.val.property, f.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cutList (S : Submodule K (Module.Dual K V)) : List V → Submodule K (Module.Dual K V)
  | [] => S
  | v :: vs => cutList (cutSpace v S) vs

/-- At each stage this allows any additional principal-open constraint
depending on the earlier chosen factors and still obtains the exact cut. -/
theorem repeated_conormal_cut [Infinite K] {I : Type*} [Fintype I]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (P : List (A ⊕ B → K) → (A ⊕ B → K) → Prop) (hp : ∀ l, Generic (P l))
    (l : List (A ⊕ B → K)) (F : I → Submodule K (Module.Dual K V)) (n : ℕ) :
    ∃ s : List (A ⊕ B → K), s.length = n ∧
      (∀ j : Fin s.length, P (l ++ s.take j.val) s[j]) ∧
      ∀ i, finrank K (cutList (F i) (s.map (Q ∘ freshProduct))) = finrank K (F i) - n := by
  induction n generalizing l F with
  | zero => exact ⟨[],rfl,fun j => j.elim0,fun _ => rfl⟩
  | succ n ih =>
    classical
    let J := {i : I // F i ≠ ⊥}
    have hg := generic_conormal_cut Q hQ (fun j : J => F j.val) (fun j => j.property)
    obtain ⟨z,hz,hcut⟩ := ((hp l).and hg).nonempty
    let F' := fun i => cutSpace (Q (freshProduct z)) (F i)
    have hd (i : I) : finrank K (F' i) = finrank K (F i) - 1 := by
      by_cases he : F i = ⊥
      · have hbot : F' i = ⊥ := by
          change F i ⊓ LinearMap.ker (dualEvaluation (Q (freshProduct z))) = ⊥
          rw [he,bot_inf_eq]
        rw [hbot,he]; simp
      · have h : finrank K (LinearMap.ker (conormalEval (F i) (Q (freshProduct z)))) + 1 = finrank K (F i) := hcut ⟨i,he⟩
        have hh := (cutEquiv (F i) (Q (freshProduct z))).finrank_eq
        change finrank K (F' i) = _ at hh
        omega
    obtain ⟨s,hs,hp',hr⟩ := ih (l ++ [z]) F'
    refine ⟨z :: s,by simp [hs],?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hz
      · simpa [List.append_assoc] using hp' k
    · intro i
      change finrank K (cutList (F' i) (s.map (Q ∘ freshProduct))) = _
      rw [hr,hd]
      omega

#print axioms repeated_conormal_cut

omit [FiniteDimensional K V] in
theorem mem_cutList (S : Submodule K (Module.Dual K V)) (vs : List V)
    (f : Module.Dual K V) :
    f ∈ cutList S vs ↔ f ∈ S ∧ ∀ v ∈ vs, f v = 0 := by
  induction vs generalizing S with
  | nil => simp [cutList]
  | cons v vs ih =>
    rw [cutList, ih]
    change (f ∈ S ∧ f v = 0) ∧ (∀ w ∈ vs, f w = 0) ↔ _
    simp [and_assoc]

#print axioms mem_cutList
end RectangularH3.Contact
