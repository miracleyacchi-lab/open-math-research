import G29FullPairOriginalRoster
import G29Singleton74Allowed

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix FullPair1011 FullPairRoles
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem roster74_mask :
    originalRosterMask 363=2^74 ∧ originalRosterMask 594=2^74 := by
  decide +kernel

private theorem roster_singleton_of_mask (i : Fin 608) (h : originalRosterMask i=2^74) :
    originalRoster i=axis 74 := by
  funext k
  unfold originalRoster
  rw [h]
  simp only [Nat.testBit_two_pow,decide_eq_true_eq,axis,Fin.ext_iff]
  rfl

theorem original_singleton74_endpoint :
    (∀ j, WideBlockAllowed owner originalRoster exp01 (rows74 j)) ∧
    (∀ j k, classify k ≠ (37 : Fin 38) → (rows74 j).2 k = 0) ∧
    ∃ x y, Function.Surjective (wideBlock classify (37 : Fin 38) rows74 x y).mulVec :=
  ⟨rows74_allowed (roster_singleton_of_mask _ roster74_mask.1)
    (roster_singleton_of_mask _ roster74_mask.2),rows74_support, x74,y74,block74_surjective⟩

theorem original_full_width33 (g : Fin 38) (hg : 5≤g.val) :
    ∃ (I : Type) (_ : Fintype I) (R : I → WideRow 608 25 47 75),
      (∀ j, WideBlockAllowed owner originalRoster exp01 (R j)) ∧
      (∀ j k, classify k ≠ g → (R j).2 k = 0) ∧
      ∃ x y, Function.Surjective (wideBlock classify g R x y).mulVec := by
  by_cases hs : g=37
  · subst g
    exact ⟨Fin 1175,inferInstance,rows74,original_singleton74_endpoint⟩
  · have hval : g.val ≠ 37 := fun h => hs (Fin.ext h)
    let b : Fin 32 := ⟨g.val-5,by have := g.isLt; omega⟩
    have hgb : group b=g := by
      apply Fin.ext
      change 5+(g.val-5)=g.val
      omega
    rw [← hgb]
    exact ⟨FullPair1011.Column,inferInstance,movedRows b (relabel b),original_all_full_full b⟩

#print axioms original_singleton74_endpoint
#print axioms original_full_width33
end
end RectangularH3.External.G29
