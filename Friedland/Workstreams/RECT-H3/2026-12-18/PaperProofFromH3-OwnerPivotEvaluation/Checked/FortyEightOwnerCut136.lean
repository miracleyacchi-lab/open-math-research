import FortyEightCommonOwnerGeneric135
import FortyEightOwnerPivot136
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Apply (8) to the actual annihilators of the marked owners in a
tuple. The cuts are allowed to depend on all coordinates. -/
namespace RectangularH3.FortyEight
open Set Module
noncomputable section
variable {L A I : Type*} [Fintype A] [Fintype I] {n : ℕ}

theorem actual_owner_cut136 (z : L × A → ℂ)
    (hz : AlgebraicIndependent ℚ z)
    (m : Fin n → ℕ) (owner : ∀ t, Fin (m t) → L)
    (x : I ↪ L)
    (hdisj : ∀ (i : I) (t : Fin n) (j : Fin (m t)), x i ≠ owner t j)
    (hli : ∀ t, LinearIndependent ℂ (fun j a => z (owner t j,a)))
    (C : Fin n → Submodule ℂ (Dual ℂ (A → ℂ)))
    (hC : ∀ t, C t ≤ (Submodule.span ℂ
      (range fun (j : Fin (m t)) (a : A) => z (owner t j,a))).dualAnnihilator) :
    min (finrank ℂ (productSpace C))
      (Fintype.card I - ∑ t,
        (Fintype.card A - m t - finrank ℂ (C t))*finrank ℂ (C t)) ≤
      finrank ℂ ((productSpace C).map (evaluationOn27 (fun i a => z (x i,a)))) := by
  let s : Set (L × A) := {u | ∃ t j, u.1 = owner t j}
  let t : Set (L × A) := range fun u : I × A => (x u.1,u.2)
  have hst : Disjoint s t := by
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨k,j,hj⟩ ⟨v,rfl⟩
    exact hdisj v.1 k j hj
  let K := IntermediateField.adjoin ℚ (z '' s)
  have hi : AlgebraicIndependent K (fun u : t => z u.val) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (hz.adjoin_of_disjoint hst)
  let e : I × A ↪ t := ⟨fun u => ⟨(x u.1,u.2),mem_range_self u⟩, by
    intro u v h
    have h' := congrArg Subtype.val h
    exact Prod.ext (x.injective (congrArg Prod.fst h')) (congrArg (fun w : L × A => w.2) h')⟩
  have hxe := hi.comp e e.injective
  let v (k : Fin n) (j : Fin (m k)) (a : A) : K :=
    ⟨z (owner k j,a), IntermediateField.subset_adjoin ℚ _ ⟨_, ⟨k,j,rfl⟩,rfl⟩⟩
  have hv (k : Fin n) : LinearIndependent K (v k) := by
    apply linearIndependent_algebraMap_comp_iff (S := ℂ) |>.mp
    exact hli k
  choose p hp hspan using (fun k => owner_pivot_basis136 (F := ℂ) (v k) (hv k))
  exact actual_cut_evaluation134 _ p hp C (fun k => (hC k).trans_eq (hspan k).symm)
    (fun i a => z (x i,a)) hxe

#print axioms actual_owner_cut136
end
end RectangularH3.FortyEight
