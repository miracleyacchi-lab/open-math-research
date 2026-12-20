import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import SharedSpineSchubertNormalAffineMatrix

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
variable {K B D : Type} [Field K] [DecidableEq B]
variable {b₀ k f d : ℕ}

abbrev NormalScalarCrossRows (batch : Fin k → B) (g : B) (d f : ℕ) :=
  Fin d ⊕ ({i : Fin k // batch i = g} × Fin f)

def scalarCrossOriginalIndex (hfd : f ≤ d) (batch : Fin k → B) (g : B) (j : Fin k) :
    NormalScalarCrossRows batch g d f → Fin k × Fin d :=
  fun a => a.elim (fun l => (j,l)) (fun p => (p.1.val,Fin.castLE hfd p.2))

omit [DecidableEq B] in
theorem scalarCrossOriginalIndex_injective (hfd : f ≤ d) (batch : Fin k → B)
    (g : B) (j : Fin k) (hj : batch j ≠ g) :
    Function.Injective (scalarCrossOriginalIndex hfd batch g j) := by
  rintro (l | ⟨i,l⟩) (m | ⟨i',m⟩) h
  · exact congrArg Sum.inl (congrArg Prod.snd h)
  · have e : j = i'.val := congrArg Prod.fst h
    exact (hj (e.symm ▸ i'.property)).elim
  · have e : i.val = j := congrArg Prod.fst h
    exact (hj (e ▸ i.property)).elim
  · have hI : i = i' := Subtype.ext (congrArg Prod.fst h)
    have hG : Fin.castLE hfd l = Fin.castLE hfd m := congrArg Prod.snd h
    have hF : l = m := Fin.castLE_injective _ hG
    subst i'; subst m; rfl

/-- FULL_MULTIBATCH (3), specialized to the proven fixed first-f inclusion.
This is a determinant in the exact common normal-affine H variables, not a
separate potential chart. -/
noncomputable def normalScalarCrossGuard (hfd : f ≤ d) (batch : Fin k → B)
    (g : B) (j : Fin k) (e : NormalScalarCrossRows batch g d f ↪ Fin b₀) :
    MvPolynomial (NormalFrameAffineVars b₀ k f d D) K :=
  (Matrix.of fun a b : NormalScalarCrossRows batch g d f =>
    let p := scalarCrossOriginalIndex hfd batch g j a
    X (.inr (.inl (p.1,.inl (e b),p.2)))).det

theorem normalScalarCrossGuard_ne_zero (hfd : f ≤ d) (batch : Fin k → B)
    (g : B) (j : Fin k) (hj : batch j ≠ g) (e : NormalScalarCrossRows batch g d f ↪ Fin b₀) :
    (normalScalarCrossGuard (K := K) (D := D) hfd batch g j e) ≠ 0 := by
  classical
  let p := scalarCrossOriginalIndex hfd batch g j
  have hp := scalarCrossOriginalIndex_injective hfd batch g j hj
  let v : NormalFrameAffineVars b₀ k f d D → K :=
    Sum.elim (fun _ => 0) (Sum.elim (fun q =>
      q.2.1.elim (fun y => if ∃ a, p a = (q.1,q.2.2) ∧ e a = y then 1 else 0)
        (fun _ => 0)) (fun _ => 0))
  let M : Matrix (NormalScalarCrossRows batch g d f) (NormalScalarCrossRows batch g d f)
      (MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) :=
    Matrix.of fun a b => X (.inr (.inl ((p a).1,.inl (e b),(p a).2)))
  have hM : M.map (eval v) = 1 := by
    ext a b
    have hh : (∃ z, p z = ((p a).1,(p a).2) ∧ e z = e b) ↔ a = b := by
      constructor
      · rintro ⟨z,hp',he'⟩
        exact (hp hp').symm.trans (e.injective he')
      · rintro rfl
        exact ⟨a,rfl,rfl⟩
    change eval v (X (.inr (.inl ((p a).1,.inl (e b),(p a).2)))) = _
    rw [eval_X]
    change (if ∃ z, p z = ((p a).1,(p a).2) ∧ e z = e b then 1 else 0) = _
    by_cases h : a = b
    · rw [if_pos (hh.mpr h), Matrix.one_apply, if_pos h]
    · rw [if_neg (fun hz => h (hh.mp hz)), Matrix.one_apply, if_neg h]
  intro h
  change M.det = 0 at h
  have he : eval v M.det = (M.map (eval v)).det := (eval v).map_det M
  rw [h,map_zero,hM,Matrix.det_one] at he
  exact zero_ne_one he

theorem normalScalarCrossGuard_reads_direct (hfd : f ≤ d) (batch : Fin k → B)
    (g : B) (j : Fin k) (e : NormalScalarCrossRows batch g d f ↪ Fin b₀)
    (x : NormalFrameAffineVars b₀ k f d D → K)
    (hx : eval x (normalScalarCrossGuard hfd batch g j e) ≠ 0) :
    LinearIndependent K (fun (a : NormalScalarCrossRows batch g d f) (y : Fin b₀) =>
      let p := scalarCrossOriginalIndex hfd batch g j a
      x (.inr (.inl (p.1,.inl y,p.2)))) := by
  classical
  let p := scalarCrossOriginalIndex hfd batch g j
  let M : Matrix (NormalScalarCrossRows batch g d f) (NormalScalarCrossRows batch g d f)
      (MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) :=
    Matrix.of fun a b => X (.inr (.inl ((p a).1,.inl (e b),(p a).2)))
  change eval x M.det ≠ 0 at hx
  have hM : IsUnit (M.map (eval x)) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr
      ((show eval x M.det = (M.map (eval x)).det from (eval x).map_det M) ▸ hx))
  apply LinearIndependent.of_comp (LinearMap.funLeft K K e)
  have he : (fun (a : NormalScalarCrossRows batch g d f) =>
      LinearMap.funLeft K K e (fun y => x (.inr (.inl ((p a).1,.inl y,(p a).2))))) =
        (M.map (eval x)).row := by
    funext a b
    change x (.inr (.inl ((p a).1,.inl (e b),(p a).2))) =
      eval x (X (.inr (.inl ((p a).1,.inl (e b),(p a).2))))
    simp
  change LinearIndependent K (fun a : NormalScalarCrossRows batch g d f =>
      LinearMap.funLeft K K e (fun y => x (.inr (.inl ((p a).1,.inl y,(p a).2)))))
  rw [he]
  exact Matrix.linearIndependent_rows_of_isUnit hM

#print axioms normalScalarCrossGuard_ne_zero
end RectangularH3.SharedSpine
