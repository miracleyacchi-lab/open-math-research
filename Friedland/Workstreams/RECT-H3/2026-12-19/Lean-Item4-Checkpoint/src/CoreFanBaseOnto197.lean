import CoreFanRecordExact197

/-! The selected base rows span the common quotient. Extending each
selected vector by zero gives surjectivity of the *literal* full core
row map, even after adding arbitrary spare maps. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

variable {K P S Z Q I : Type*} [Field K] [Fintype P] [Fintype S]
  [Fintype I] [AddCommGroup Q] [Module K Q]

theorem coreBlockMap_apply197 (F : P → (Z → K) →ₗ[K] Q) (w : P × Z → K) :
    coreBlockMap196 F w = ∑ p, F p (fun z => w (p,z)) := by
  rw [coreBlockMap196,LinearMap.sum_apply]
  rfl

theorem coreFan_extend_onto197 (F : P → (Z → K) →ₗ[K] Q)
    (Fsp : S → (Z → K) →ₗ[K] Q) (e : I ↪ P)
    (onto : Function.Surjective (fun v : I → Z → K => ∑ i, F (e i) (v i))) :
    Function.Surjective (coreBlockMap196 (Sum.elim F Fsp)) := by
  classical
  intro q
  obtain ⟨v,rfl⟩ := onto q
  let ext : P → (Z → K) :=
    fun p => if h : p ∈ Set.range e then v (Classical.choose h) else 0
  have he (i : I) : ext (e i)=v i := by
    have h : e i ∈ Set.range e := ⟨i,rfl⟩
    simp only [ext,dif_pos h]
    exact congrArg v (e.injective (Classical.choose_spec h))
  let w : (P ⊕ S) × Z → K := fun x => Sum.elim ext (fun _ => 0) x.1 x.2
  refine ⟨w,?_⟩
  rw [coreBlockMap_apply197,Fintype.sum_sum_type]
  change (∑ p, F p (ext p)) + (∑ s, Fsp s 0) = ∑ i,F (e i) (v i)
  simp only [map_zero,Finset.sum_const_zero,add_zero]
  calc
    (∑ p, F p (ext p)) = ∑ p ∈ Finset.univ.map e, F p (ext p) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      have h : p ∉ Set.range e := by
        rintro ⟨i,rfl⟩
        exact hp (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      have hzero : ext p=0 := dif_neg h
      rw [hzero,map_zero]
    _ = ∑ i, F (e i) (v i) := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun i _ => congrArg (F (e i)) (he i))

#print axioms coreFan_extend_onto197
end RectangularH3.FortyEight.SmallWide
