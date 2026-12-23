import DualMaskedCanonical1225

namespace RectangularH3.MaskedPeriod1140
open scoped BigOperators

/-- Add marks whose two masked factors vanish. All physical velocities of
new marks can be zero, so a true rank test is reusable at larger mark counts. -/
theorem pad_canonical_dual1225 {a b c r k q n l : Nat}
    (hw : ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ, ∃ z : Fin r→Fin c→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB r q) y)
        (liftMask (canonicalC r q n l) z)).mulVec) :
    ∃ x : Fin (r+k)→Fin a→ℂ, ∃ y : Fin (r+k)→Fin b→ℂ, ∃ z : Fin (r+k)→Fin c→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB (r+k) q) y)
        (liftMask (canonicalC (r+k) q n l) z)).mulVec := by
  classical
  obtain ⟨x,y,z,h⟩ := hw
  let X : Fin (r+k) → Fin a → ℂ := Fin.addCases x (fun _ _=>0)
  let Y : Fin (r+k) → Fin b → ℂ := Fin.addCases y (fun _ _=>0)
  let Z : Fin (r+k) → Fin c → ℂ := Fin.addCases z (fun _ _=>0)
  refine ⟨X,Y,Z,?_⟩
  intro V
  obtain ⟨v,hv⟩ := h V
  refine ⟨fun (p,s)=>Fin.addCases (fun p=>v (p,s)) (fun _=>0) p,?_⟩
  funext ⟨i,j,u⟩
  rw [tangentMatrix_action,Fin.sum_univ_add]
  have hh:=congrFun hv (i,j,u)
  rw [tangentMatrix_action] at hh
  rw [←hh]
  simp [X,Y,Z,liftMask,canonicalB,canonicalC]

#print axioms pad_canonical_dual1225
end RectangularH3.MaskedPeriod1140
