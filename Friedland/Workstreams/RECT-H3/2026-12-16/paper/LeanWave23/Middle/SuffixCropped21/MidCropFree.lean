import MidCropGlue
import MidFreeGate

namespace RectangularH3.Packet.Crop
open Shift
variable {a b c w f v q u s t masks : ℕ} {idx : ℕ → ℕ}

theorem grid (hc : 0<c) (ht : testFree a b c w f v q u s t masks idx = true) :
    GridSpan a b c (expected a b c) := by
  simp only [testFree,Bool.and_eq_true,beq_iff_eq,and_assoc] at ht
  obtain ⟨hr,hf,hq,hs,he,hw⟩ := ht
  let σ := Flow.perm hf
  let μ := Flow.perm hq
  let τ := Flow.perm hs
  let M := fun i : Fin a => Flow.val w i.val
  let R := Atlas.rank a b c
  have hmass : ∑ i : Fin a, M i=R := (Mono.sum_total (Flow.val w) a).trans hr
  have hne (i : Fin a) : σ i≠i := by
    have hi := Atlas.every_ok he i.val i.isLt
    simp only [Free.edge,Bool.and_eq_true,bne_iff_ne] at hi
    intro h
    have h' := congrArg Fin.val h
    exact hi.1 h'
  have ha (i : Fin a) : Apart (τ i) (σ.symm (τ i)) (μ i) i := by
    have hi := Atlas.every_ok he i.val i.isLt
    simp only [Free.edge,Free.separate,Bool.and_eq_true,bne_iff_ne,and_assoc] at hi
    obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hi
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro hij <;> have hp := congrArg Fin.val hij
    · exact h₁ hp
    · exact h₂ hp
    · exact h₃ hp
    · exact h₄ hp
    · exact h₅ hp
    exact h₆ hp
  have hrank : expected a b c=R := by rw [expected,Nat.ceilDiv_eq_add_pred_div]; rfl
  rw [hrank]
  have facts (i : Fin a) := Bool.and_eq_true_iff.mp (Atlas.every_ok hw i.val i.isLt)
  exact Crop.permuted M (fun i => AllMask.mask masks i.val)
    (fun i => Free.D b w f i.val) (fun i => idx (6*i.val)) (fun i => idx (6*i.val+1)) (fun i => idx (6*i.val+2))
    (fun i => idx (6*i.val+3)) (fun i => idx (6*i.val+4)) (fun i => idx (6*i.val+5)) σ μ τ hmass hc hne ha
    (fun i => (facts i).1) (fun i => (facts i).2)
#print axioms grid
end RectangularH3.Packet.Crop
