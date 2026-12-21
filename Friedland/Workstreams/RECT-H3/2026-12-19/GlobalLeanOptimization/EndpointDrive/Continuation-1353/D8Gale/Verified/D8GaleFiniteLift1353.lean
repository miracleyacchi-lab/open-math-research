import GaleCells
import ModularLift

namespace RectangularH3.Gale
open Matrix Nodal MvPolynomial
noncomputable section

variable {A B R S J : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype S] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

/-- Integer evaluation of the complete actual Gale operator. The same x,y
are used in both arms and in every pair row; labels are the supplied s. -/
def integralGaleTest (s : S → R) (L : J → S → ℤ) (x : R → A → ℤ) (y : R → B → ℤ) :
    Matrix (GaleRow A B R S J) (S × B × A) ℤ :=
  fun u (t,j,i) =>
    match u with
    | .inl (r,k,l) => if j=k ∧ i=l then L r t else 0
    | .inr (q,v) => if t=q then
      match v with
      | .inl p => y p j * x p i
      | .inr (.inl l) => if i=l then y (s q) j else 0
      | .inr (.inr k) => if j=k then x (s q) i else 0
      else 0

omit [Fintype A] [Fintype B] [Fintype R] [Fintype S] [Fintype J] in
theorem integralGaleTest_actual1353 (s : S → R) (L : J → S → ℤ)
    (x : R → A → ℤ) (y : R → B → ℤ) :
    (integralGaleTest s L x y).map (Int.castRingHom ℂ) =
      (test s (fun r t => (L r t : ℂ))).map
        (eval (fun (p,u) => u.elim (fun a => (x p a : ℂ)) (fun b => (y p b : ℂ)))) := by
  ext u v
  rcases v with ⟨t,j,i⟩
  rcases u with ⟨r,k,l⟩|⟨q,v⟩
  · by_cases h : j=k ∧ i=l <;> simp [integralGaleTest,test,h]
  · rcases v with p|l|k
    · by_cases h : t=q <;> simp [integralGaleTest,test,h]
    · by_cases h : t=q <;> by_cases hi : i=l <;> simp [integralGaleTest,test,h,hi]
    · by_cases h : t=q <;> by_cases hj : j=k <;> simp [integralGaleTest,test,h,hj]

/-- The finite entrywise certificate is for the complete integer operator,
which is lifted by the established modular-inverse theorem. The finite
certificate may be proved via kernel elimination, not expanded here. -/
theorem actual_gale_of_mod_left_inverse1353 {p : Nat} [Nontrivial (ZMod p)]
    (s : S → R) (L : J → S → ℤ) (x : R → A → ℤ) (y : R → B → ℤ)
    (H : Matrix (S × B × A) (GaleRow A B R S J) (ZMod p))
    (hH : H * (integralGaleTest s L x y).map (Int.castRingHom (ZMod p)) = 1) :
    GaleDirect s (fun r t => (L r t : ℂ)) (fun q i => (x q i : ℂ)) (fun q j => (y q j : ℂ)) := by
  classical
  let M := integralGaleTest s L x y
  have hm : M.transpose.map (Int.castRingHom (ZMod p)) * H.transpose = 1 := by
    have hh := congrArg Matrix.transpose hH
    rw [Matrix.transpose_mul, Matrix.transpose_one] at hh
    exact hh
  obtain ⟨K,hK⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (int_matrix_surjective_of_mod_rightInverse (F:=ℂ) M.transpose H.transpose hm)
  have hl : K.transpose * M.map (Int.castRingHom ℂ) = 1 := by
    have hh := congrArg Matrix.transpose hK
    rw [Matrix.transpose_mul, Matrix.transpose_one] at hh
    exact hh
  apply (test_iff s (fun r t => (L r t : ℂ))
    (fun (p,u) => u.elim (fun a => (x p a : ℂ)) (fun b => (y p b : ℂ)))).mp
  rw [← integralGaleTest_actual1353 s L x y]
  intro u v huv
  have hh := congrArg K.transpose.mulVec huv
  simpa only [Matrix.mulVec_mulVec, show integralGaleTest s L x y = M from rfl,
    hl, Matrix.one_mulVec] using hh

#print axioms actual_gale_of_mod_left_inverse1353
end
end RectangularH3.Gale
