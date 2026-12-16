import FortyEightTightFrame
import FortyEightOwnerExit

/-! Feed true unit tight frames directly to the mixed exit.
No subcode support hypothesis remains at this interface. -/
namespace RectangularH3.FortyEight
open Matrix Module
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  {a b n : ℕ}

theorem tight_support (A : Matrix I J ℂ) (h : UnitTight A)
    (hn : 0 < Fintype.card I) (hr : 0 < Fintype.card J)
    (W : Submodule ℂ (I → ℂ)) (hw : W ≤ LinearMap.range A.mulVecLin) :
    Fintype.card I * (dimR W / dimR (LinearMap.range A.mulVecLin)) ≤
      (codeSupport W).card := by
  classical
  obtain ⟨he,hp⟩ := tight_frame_projection A h
  have hc : 0 < (finrank ℂ (LinearMap.range A.mulVecLin) : ℝ) := by
    rw [he]
    exact_mod_cast hr
  apply balanced_support_bound hp hw hn hc
  intro w hw i hi
  by_contra hnz
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,hnz⟩)

theorem tight_mixed_data
    (P C : Fin b → Submodule ℂ (Dual ℂ (Fin a → ℂ)))
    (owner : I → Fin b) (x : I → Fin a → ℂ) (A : Matrix I J ℂ)
    (h : UnitTight A) (hn : 0 < Fintype.card I) (hr : 0 < Fintype.card J)
    {Kmax Budget : ℝ}
    (he : OutsideEvaluation owner x (fun j => P j ⊓ C j) (cutSize P C) Kmax n)
    (hc : colRank (diagonals x (fun j => P j ⊓ C j))
      (LinearMap.range A.mulVecLin) ≤ Budget) :
    MixedData P C owner x (LinearMap.range A.mulVecLin) n Kmax Budget :=
  ⟨tight_support A h hn hr,he,hc⟩

#print axioms tight_support
#print axioms tight_mixed_data
end RectangularH3.FortyEight
