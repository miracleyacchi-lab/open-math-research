import EvenDivisorActiveRows1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The reserved rows are not counted. Exact injection on the active
rows is inherited from the real filled interval schedule. -/
theorem active_desired_inj1550 {R f e m k l:ℕ}
    (W:Fin (R+2)→ℕ) (col:∀j:Fin (R+2),Fin (W j)→Fin k)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ)
    (ρ:Equiv.Perm (Fin R)) (hOrd:∀h:Fin 2,W (ordinaryIdx1405 h)≤e)
    (hKill:∀ X:Fin k→Fin l→ℂ,
      (∀ j i,dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s) x)=0)→X=0) :
    let Wm:=fun j=>W (markedIdx1405 (ρ j))
    let V₀:=fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h))
    let V:=activeMarkCoeff1520 (f:=f) Wm (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))
    Function.Injective ((paperDesiredTests1405 t ζ V₀ V).submatrix (activeTestRows1520 R f m) id).mulVec := by
  classical
  dsimp only
  let Wm:=fun j=>W (markedIdx1405 (ρ j))
  let V₀:=fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h))
  let V:=activeMarkCoeff1520 (f:=f) Wm (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))
  let M:=paperDesiredTests1405 (W:=Wm) t ζ V₀ (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))
  have hEq:(paperDesiredTests1405 t ζ V₀ V).submatrix (activeTestRows1520 R f m) id=M:=by
    ext row rx
    rcases row with ⟨h|j,i⟩
    · rfl
    · change (∑s:Fin (reservedWidths1520 Wm f (Fin.castAdd f j)),
        t i^s.val*V (Fin.castAdd f j) s rx.1)*ζ i rx.2=
          (∑s:Fin (Wm j),t i^s.val*testColumn1405 (col (markedIdx1405 (ρ j))) s rx.1)*ζ i rx.2
      congr 1
      unfold V
      simp_rw [activeMarkCoeff_read1520]
      apply Fintype.sum_equiv (finCongr (reservedWidths_left1520 Wm j))
      intro s
      rfl
  change Function.Injective ((paperDesiredTests1405 t ζ V₀ V).submatrix (activeTestRows1520 R f m) id).mulVec
  rw [hEq]
  exact desired_rank_of_schedule1405 W col t ζ ρ hOrd hKill
#print axioms active_desired_inj1550
end
end RectangularH3.Four.V24
