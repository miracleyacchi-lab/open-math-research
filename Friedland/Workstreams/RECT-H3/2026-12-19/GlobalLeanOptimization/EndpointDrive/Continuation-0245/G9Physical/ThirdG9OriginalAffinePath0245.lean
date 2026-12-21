import ThirdG9MovedMatrix0245

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix MvPolynomial

structure G9MovedRoster0245 (a b r : ℕ) (B : Type*) where
  move : B → G9MovedBridge0245 a b r
  labels : Function.Injective (fun b => (move b).label)
  leftOutside : ∀ b t, (move b).label ≠ (move t).leftOwner
  rightOutside : ∀ b t, (move b).label ≠ (move t).rightOwner

/-- Explicit unaltered marks and one δ-shift per original bridge label.
The affine map does not allocate any virtual mark. -/
noncomputable def g9MovedFirstPoly0245 {a b r : ℕ} {B : Type*}
    (x : Fin r → Fin a → ℂ) (R : G9MovedRoster0245 a b r B)
    (t : Fin r) (i : Fin a) : MvPolynomial Unit ℂ := by
  classical
  exact if h : ∃ q, (R.move q).label=t then
    let q := Classical.choose h
    C (x (R.move q).leftOwner i) + X () * C ((R.move q).dx i)
  else C (x t i)

noncomputable def g9MovedSecondPoly0245 {a b r : ℕ} {B : Type*}
    (y : Fin r → Fin b → ℂ) (R : G9MovedRoster0245 a b r B)
    (t : Fin r) (j : Fin b) : MvPolynomial Unit ℂ := by
  classical
  exact if h : ∃ q, (R.move q).label=t then
    let q := Classical.choose h
    C (y (R.move q).rightOwner j) + X () * C ((R.move q).dy j)
  else C (y t j)

theorem g9_moved_first_at0245 {a b r : ℕ} {B : Type*}
    (x : Fin r → Fin a → ℂ) (R : G9MovedRoster0245 a b r B) (z : Unit → ℂ) (q : B) :
    (fun i => eval z (g9MovedFirstPoly0245 x R (R.move q).label i)) =
      (fun i => eval z (g9MovedFirstPoly0245 x R (R.move q).leftOwner i)) + z ()•(R.move q).dx := by
  classical
  have ex : ∃ u, (R.move u).label = (R.move q).label := ⟨q,rfl⟩
  have hh : Classical.choose ex = q := R.labels (Classical.choose_spec ex)
  have hn : ¬∃ u, (R.move u).label = (R.move q).leftOwner :=
    fun ⟨u,hu⟩ => R.leftOutside u q hu
  funext i
  simp [g9MovedFirstPoly0245,ex,hh,hn,smul_eq_mul]

theorem g9_moved_second_at0245 {a b r : ℕ} {B : Type*}
    (y : Fin r → Fin b → ℂ) (R : G9MovedRoster0245 a b r B) (z : Unit → ℂ) (q : B) :
    (fun j => eval z (g9MovedSecondPoly0245 y R (R.move q).label j)) =
      (fun j => eval z (g9MovedSecondPoly0245 y R (R.move q).rightOwner j)) + z ()•(R.move q).dy := by
  classical
  have ex : ∃ u, (R.move u).label = (R.move q).label := ⟨q,rfl⟩
  have hh : Classical.choose ex = q := R.labels (Classical.choose_spec ex)
  have hn : ¬∃ u, (R.move u).label = (R.move q).rightOwner :=
    fun ⟨u,hu⟩ => R.rightOutside u q hu
  funext i
  simp [g9MovedSecondPoly0245,ex,hh,hn,smul_eq_mul]

#print axioms g9_moved_first_at0245
#print axioms g9_moved_second_at0245
end
end RectangularH3.ThirdG9
