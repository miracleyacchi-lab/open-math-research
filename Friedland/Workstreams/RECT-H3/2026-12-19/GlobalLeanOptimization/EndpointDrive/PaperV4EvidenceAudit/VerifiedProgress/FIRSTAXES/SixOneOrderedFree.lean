import SixOneActualOrdinary143

open Function
namespace SixOneOrderedFree

theorem outside_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Submodule ℂ V) (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ∃ y : V, y ∉ A ∧ y ∉ B := by
  have eA : ∃ x : V, x ∉ A := by
    by_contra! h
    exact hA (eq_top_iff.mpr fun x _ => h x)
  have eB : ∃ x : V, x ∉ B := by
    by_contra! h
    exact hB (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨a,ha⟩ := eA
  obtain ⟨b,hb⟩ := eB
  by_cases haB : a ∈ B
  · by_cases hbA : b ∈ A
    · refine ⟨a+b,?_,?_⟩
      · intro hab
        exact ha (by simpa using A.sub_mem hab hbA)
      · intro hab
        exact hb (by simpa using B.sub_mem hab haB)
    · exact ⟨b,hbA,hb⟩
  · exact ⟨a,ha,haB⟩

theorem ordered_outside_at_fixed_third {V T : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] (used : Submodule ℂ V) (hu : used ≠ ⊤)
    (W : Submodule ℂ T) (productAtZ : V →ₗ[ℂ] T)
    (hw : ∃ y, productAtZ y ∉ W) :
    ∃ y, y ∉ used ∧ productAtZ y ∉ W := by
  have hp : W.comap productAtZ ≠ ⊤ := by
    obtain ⟨y,hy⟩ := hw
    intro h
    exact hy (show y ∈ W.comap productAtZ by rw [h]; exact Submodule.mem_top)
  exact outside_two used (W.comap productAtZ) hu hp

open RectangularH3.FirstAxes.SixOne Module

theorem actualOrderedUnusedOrdinary {I J B C : Type*} [Fintype I] [Fintype J]
    (H : Submodule ℂ (B → ℂ)) (P : (B → ℂ) →ₗ[ℂ] (I → ℂ))
    (Q : (C → ℂ) →ₗ[ℂ] (J → ℂ)) (hP : Surjective (P.domRestrict H))
    (hQ : Surjective Q)
    (used : Submodule ℂ H) (hu : used ≠ ⊤)
    (W : Submodule ℂ (I × J → ℂ)) (hW : W ≠ ⊤) :
    ∃ (y : H) (z : C → ℂ), y ∉ used ∧
      (fun p : I×J => P y.val p.1 * Q z p.2) ∉ W := by
  obtain ⟨y₀,z,h₀⟩ := sixActualOrdinaryLiftOutside143 H P Q hP hQ W hW
  let M : H →ₗ[ℂ] (I × J → ℂ) :=
    { toFun := fun y p => P y.val p.1 * Q z p.2
      map_add' := by intro x y; ext p; simp [add_mul]
      map_smul' := by intro c y; ext p; simp [mul_assoc] }
  obtain ⟨y,hy,hw⟩ := ordered_outside_at_fixed_third used hu W M ⟨y₀,h₀⟩
  exact ⟨y,z,hy,hw⟩

inductive SlotFills {H Z T : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup T] [Module ℂ T] (product : H → Z → T) :
    ℕ → Submodule ℂ H → Submodule ℂ T → Prop
  | done (n S) : SlotFills product n S ⊤
  | next {n S W} (y : H) (z : Z) (hy : y ∉ S) (hw : product y z ∉ W)
      (tail : SlotFills product n (S ⊔ Submodule.span ℂ {y})
        (W ⊔ Submodule.span ℂ {product y z})) : SlotFills product (n+1) S W

theorem actualOrderedSlotFills {I J B C : Type*} [Fintype I] [Fintype J]
    (H : Submodule ℂ (B → ℂ)) [FiniteDimensional ℂ H]
    (P : (B → ℂ) →ₗ[ℂ] (I → ℂ)) (Q : (C → ℂ) →ₗ[ℂ] (J → ℂ))
    (hP : Surjective (P.domRestrict H)) (hQ : Surjective Q)
    (S : Submodule ℂ H) (W : Submodule ℂ (I × J → ℂ)) (n : ℕ)
    (hSlots : finrank ℂ S + n ≤ finrank ℂ H)
    (hBudget : finrank ℂ (I × J → ℂ) ≤ finrank ℂ W + n) :
    SlotFills (fun y : H => fun z : C → ℂ => fun p : I × J => P y.val p.1 * Q z p.2)
      n S W := by
  induction n generalizing S W with
  | zero =>
    have ht : W = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le W) (by simpa using hBudget))
    subst W
    exact SlotFills.done 0 S
  | succ n ih =>
    by_cases ht : W = ⊤
    · subst W
      exact SlotFills.done (n+1) S
    have hs : S ≠ ⊤ := by
      intro h
      rw [h, finrank_top] at hSlots
      omega
    obtain ⟨y,z,hy,hw⟩ := actualOrderedUnusedOrdinary H P Q hP hQ S hs W ht
    let v : I × J → ℂ := fun p => P y.val p.1 * Q z p.2
    let S' := S ⊔ Submodule.span ℂ {y}
    let W' := W ⊔ Submodule.span ℂ {v}
    apply SlotFills.next y z hy hw
    have hS' : finrank ℂ S' ≤ finrank ℂ S + 1 := by
      have he := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℂ {y})
      have hy0 : y ≠ 0 := fun h => hy (h ▸ S.zero_mem)
      have hle : finrank ℂ (Submodule.span ℂ {y}) ≤ 1 := (finrank_span_singleton hy0).le
      dsimp only [S']
      omega
    have hv : v ∈ W' := (show Submodule.span ℂ {v} ≤ W' from le_sup_right)
      (Submodule.subset_span (by simp))
    have hlt : W < W' := lt_of_le_of_ne le_sup_left (fun h => hw (h.symm ▸ hv))
    have hdim : finrank ℂ W < finrank ℂ W' := Submodule.finrank_lt_finrank_of_lt hlt
    exact ih S' W' (by omega) (by omega)

theorem actualOrderedAppend {I J B C : Type*} [Fintype I] [Fintype J] {m : ℕ}
    (H : Submodule ℂ (B → ℂ))
    (P : (B → ℂ) →ₗ[ℂ] (I → ℂ)) (Q : (C → ℂ) →ₗ[ℂ] (J → ℂ))
    (hP : Surjective (P.domRestrict H)) (hQ : Surjective Q)
    (used : Fin m → H) (hi : LinearIndependent ℂ used)
    (hu : Submodule.span ℂ (Set.range used) ≠ ⊤)
    (W : Submodule ℂ (I × J → ℂ)) (hW : W ≠ ⊤) :
    ∃ (next : Fin (m+1) → H) (z : C → ℂ),
      (∀ i : Fin m, next i.castSucc = used i) ∧ LinearIndependent ℂ next ∧
      (fun p : I×J => P (next (Fin.last m)).val p.1 * Q z p.2) ∉ W := by
  obtain ⟨y,z,hy,hw⟩ := actualOrderedUnusedOrdinary H P Q hP hQ _ hu W hW
  exact ⟨Fin.snoc used y,z,by simp,linearIndependent_finSnoc.mpr ⟨hi,hy⟩,by simpa using hw⟩

#print axioms actualOrderedUnusedOrdinary
#print axioms actualOrderedSlotFills
#print axioms actualOrderedAppend
end SixOneOrderedFree
