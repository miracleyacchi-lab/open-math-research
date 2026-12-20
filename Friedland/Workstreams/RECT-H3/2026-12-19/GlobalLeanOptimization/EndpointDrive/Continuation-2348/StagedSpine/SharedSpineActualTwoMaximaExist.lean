import SharedSpineActualMaximalMark

namespace RectangularH3.SharedSpine.Literal
open Matrix Module

/-- Pick the common raw rank and normal rank on the very same full
three-arm configuration; neither maximality is an added hypothesis. -/
theorem original_actual_two_maxima_exist (a b c r : ℕ) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ) (q : ℕ),
      (originalNormalMatrix x y z).rank = q ∧
      (∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ), (originalNormalMatrix x' y' z').rank ≤ q) ∧
      originalNormalMatrix x y z *ᵥ N = 0 ∧
      ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ) (N' : RawIndex a b c → ℂ), (originalNormalMatrix x' y' z').rank = q →
        originalNormalMatrix x' y' z' *ᵥ N' = 0 →
        finrank ℂ (LinearMap.range (rawNormal N')) ≤
          finrank ℂ (LinearMap.range (rawNormal N)) := by
  classical
  obtain ⟨x,y,z,hmax,-⟩ := original_maximal_mark_and_all_pencils a b c r
  let q := (originalNormalMatrix x y z).rank
  let P (d : ℕ) : Prop :=
    ∃ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ) (N : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = q ∧
      originalNormalMatrix x' y' z' *ᵥ N = 0 ∧
      finrank ℂ (LinearMap.range (rawNormal N)) = d
  let d₀ := finrank ℂ (LinearMap.range (rawNormal (0 : RawIndex a b c → ℂ)))
  let dmax := finrank ℂ (Fin c → ℂ)
  have h₀ : P d₀ := ⟨x,y,z,0,rfl,Matrix.mulVec_zero _,rfl⟩
  have hdim (N : RawIndex a b c → ℂ) : finrank ℂ (LinearMap.range (rawNormal N)) ≤ dmax :=
    LinearMap.finrank_range_le _
  obtain ⟨x',y',z',N,hq,hN,hp⟩ := Nat.findGreatest_spec (P := P) (hdim 0) h₀
  refine ⟨x',y',z',N,q,hq,hmax,hN,?_⟩
  intro x'' y'' z'' N' hq' hN'
  rw [hp]
  exact Nat.le_findGreatest (P := P) (hdim N') ⟨x'',y'',z'',N',hq',hN',rfl⟩

#print axioms original_actual_two_maxima_exist
end RectangularH3.SharedSpine.Literal
