import D8MarkNormComplete3771445
import BandNormalizedKernelBridge1200
namespace RectangularH3.Case3aD8Gale.MarkNorm3771422
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
abbrev cols : I ⊕ Fin 8 ≃ J := finSumFinEquiv
def phys : Matrix I J (ZMod 1009) := fun i j => mark377Physical1422 (markRow i) j
def markLeft : Matrix I I (ZMod 1009) := fun i j => left i j
abbrev markH : Matrix J (Fin 8) (ZMod 1009) := sharedH1422 (.inl 2)

private theorem freeMark : markH.submatrix (fun f => cols (.inr f)) id = 1 := by
  ext i j
  have hb : ∀ i j : Fin 8, sharedHnat1422 (.inl 2) (cols (.inr i)) j =
      if i = j then 1 else 0 := by decide +kernel
  change (sharedHnat1422 (.inl 2) (cols (.inr i)) j : ZMod 1009) =
    (1 : Matrix (Fin 8) (Fin 8) (ZMod 1009)) i j
  rw [hb, Matrix.one_apply]
  split <;> rfl

private theorem normMark (i : I) (j : I ⊕ Fin 8) :
    (markLeft * phys) i (cols j) =
      j.elim (fun q => (1 : Matrix I I (ZMod 1009)) i q) (fun f => -markH (cols (.inl i)) f) := by
  change (∑ k : I, (left i k : ZMod 1009) * mark377Physical1422 (markRow k) (cols j)) = _
  rw [all_normalized]
  cases j with
  | inl q =>
    change (res i (Fin.castLE (by decide : 49 ≤ 57) q) : ZMod 1009) = (1 : Matrix I I (ZMod 1009)) i q
    simp [res, Matrix.one_apply, Fin.ext_iff, q.isLt]
  | inr f =>
    have hf : (cols (.inr f)).val = 49+f.val := rfl
    have hh : ¬ (cols (.inr f)).val < 49 := by omega
    have he : (⟨(cols (.inr f)).val-49,by omega⟩ : Fin 8) = f := by
      apply Fin.ext
      change (cols (.inr f)).val-49 = f.val
      omega
    have hc : cols (.inl i) = Fin.castLE (by decide : 49 ≤ 57) i := rfl
    have hb := sharedHnat_bound1422 (.inl 2) (cols (.inl i)) f
    unfold res
    rw [dif_neg hh, he, ZMod.natCast_mod, Nat.cast_sub (by simpa only [←hc] using Nat.le_of_lt hb)]
    change (1009 : ZMod 1009) - (sharedHnat1422 (.inl 2) (cols (.inl i)) f : ZMod 1009) =
      - (sharedHnat1422 (.inl 2) (cols (.inl i)) f : ZMod 1009)
    rw [show (1009 : ZMod 1009) = 0 by decide, zero_sub]

theorem physical_mark377_kernel_containment1422 (z : J → ZMod 1009) (hz : phys.mulVec z = 0) :
    ∃ w, markH.mulVec w = z := by
  refine ⟨fun f => z (cols (.inr f)), ?_⟩
  exact RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
    phys markH markLeft cols freeMark normMark z hz

#print axioms all_normalized
#print axioms physical_mark377_kernel_containment1422
end RectangularH3.Case3aD8Gale.MarkNorm3771422
