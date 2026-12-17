import PaperSmallCoreRadial68
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
section
variable {Y V D : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

theorem core_head_residual68 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (h0 : Function.Injective (A 0+slotInc67 S Δ 0))
    (hA : ∀ y, P y=0 → A 0 y=A 1 y)
    (q : Fin 6 → Y) (hq : q ∈ LinearMap.ker (axisCoreMap67 A P S Δ))
    (ht : ∀ i : Fin 4, q i.succ.succ=0) :
    P (q 1)=0 ∧ q=coreHeadRadial68 (q 1) := by
  have hs : coreRow67 A P S Δ 0 (q 0)+coreRow67 A P S Δ 1 (q 1)=0 := by
    have h : axisCoreMap67 A P S Δ q=0 := hq
    rw [axisCoreMap_apply67,Fin.sum_univ_succ,
      Fin.sum_univ_succ (fun i : Fin 5 => coreRow67 A P S Δ i.succ (q i.succ))] at h
    simpa only [show (0 : Fin 5).succ = (1 : Fin 6) from rfl, ht,map_zero,Finset.sum_const_zero,add_zero] using h
  have hp := congrArg Prod.snd hs
  change (0 : D)+P (q 1)=0 at hp
  rw [zero_add] at hp
  have hsame := congrArg Prod.fst (coreRow_agree67 A P S Δ hA hp)
  have hv := congrArg Prod.fst hs
  change (A 0+slotInc67 S Δ 0) (q 0)+(A 1+slotInc67 S Δ 1) (q 1)=0 at hv
  change (A 0+slotInc67 S Δ 0) (q 1)=(A 1+slotInc67 S Δ 1) (q 1) at hsame
  rw [← hsame,← map_add] at hv
  have hzero : q 0+q 1=0 := h0 (hv.trans (map_zero _).symm)
  have hq0 : q 0= -q 1 := eq_neg_of_add_eq_zero_left hzero
  refine ⟨hp,?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coreHeadRadial68,hq0]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [coreHeadRadial68]
    · have hn0 : k.succ.succ ≠ (0 : Fin 6) := by
        intro h
        have he := congrArg Fin.val h
        change k.val+1+1=0 at he
        omega
      have hn1 : k.succ.succ ≠ (1 : Fin 6) := by
        intro h
        have he := congrArg Fin.val h
        change k.val+1+1=1 at he
        omega
      simp [coreHeadRadial68,ht k,Pi.single_eq_of_ne hn1]

end
#print axioms core_head_residual68
end RectangularH3.Paper.SmallSeam
