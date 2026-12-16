import PacketOverflowFrames

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {V : Type*} {n k l m f : ℕ}

/-- A coefficient matrix whose raw middle, ordinary third and incoming third
coordinates already contain their frame determinants. The optional
coefficient determinant clears a projected F-section or an extra frame. -/
def cleared (U : Raw n k l m → MvPolynomial V ℂ)
    (D : Fin f → Fin k → Fin m → MvPolynomial V ℂ) :
    Matrix ((Fin k × Fin l) ⊕ Fin f) (Fin n) (MvPolynomial V ℂ) :=
  fun i t => match i with
  | .inl (j,p) => U (t,.inl j) * U (t,.inr (.inl p))
  | .inr i => ∑ j, ∑ p, D i j p * (U (t,.inl j) * U (t,.inr (.inr p)))

def normalize (U : Raw n k l m → MvPolynomial V ℂ)
    (P Q : MvPolynomial V ℂ) (w : V → ℂ) (t : Raw n k l m) : ℂ :=
  eval w (U t) / (Sum.elim (fun _ => eval w P) (fun _ => eval w Q) t.2)

def clearDen (P Q S : MvPolynomial V ℂ) (i : (Fin k × Fin l) ⊕ Fin f) :
    MvPolynomial V ℂ :=
  match i with
  | .inl _ => P*Q
  | .inr _ => P*Q*S

theorem clear_eq (U : Raw n k l m → MvPolynomial V ℂ)
    (D : Fin f → Fin k → Fin m → MvPolynomial V ℂ)
    (P Q S : MvPolynomial V ℂ) (w : V → ℂ)
    (hP : eval w P ≠ 0) (hQ : eval w Q ≠ 0) (hS : eval w S ≠ 0) :
    (cleared U D).map (eval w) = rowClear (fun i => eval w (clearDen P Q S i))
      ((tests (fun i j p => eval w (D i j p) / eval w S)).map (eval (normalize U P Q w))) := by
  ext i t
  rcases i with ⟨j,p⟩|i
  · simp only [Matrix.map_apply,cleared,rowClear,clearDen,map_mul,tests,eval_X,
      normalize,Sum.elim_inl,Sum.elim_inr]
    field_simp
  · simp only [Matrix.map_apply,cleared,rowClear,clearDen,map_sum,map_mul,tests,
      eval_X,eval_C,normalize,Sum.elim_inl,Sum.elim_inr]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
    field_simp

theorem substituted_rank (U : Raw n k l m → MvPolynomial V ℂ)
    (D : Fin f → Fin k → Fin m → MvPolynomial V ℂ)
    (P Q S : MvPolynomial V ℂ) (w : V → ℂ)
    (hP : eval w P ≠ 0) (hQ : eval w Q ≠ 0) (hS : eval w S ≠ 0)
    (hseed : Function.Surjective
      ((tests (fun i j p => eval w (D i j p) / eval w S)).map
        (eval (normalize U P Q w))).mulVec) :
    Chart (fun v : V → ℂ => eval v P ≠ 0 ∧ eval v Q ≠ 0 ∧ eval v S ≠ 0 ∧
      Function.Surjective ((tests (fun i j p => eval v (D i j p) / eval v S)).map
        (eval (normalize U P Q v))).mulVec) := by
  have hp (p : V → ℂ) : eval p (P*Q*S) ≠ 0 ↔
      eval p P ≠ 0 ∧ eval p Q ≠ 0 ∧ eval p S ≠ 0 := by
    simp [and_assoc]
  apply (moving_rank (P*Q*S) (clearDen P Q S) (cleared U D) _
    (fun p hh => clear_eq U D P Q S p ((hp p).1 hh).1 ((hp p).1 hh).2.1 ((hp p).1 hh).2.2)
    w ((hp w).2 ⟨hP,hQ,hS⟩) ?_ hseed).mono
  · exact fun p hp' => ⟨((hp p).1 hp'.1).1,((hp p).1 hp'.1).2.1,((hp p).1 hp'.1).2.2,hp'.2.2⟩
  · intro i
    rcases i with ij|i
    · simp [clearDen,hP,hQ]
    · simp [clearDen,hP,hQ,hS]

#print axioms substituted_rank
end
end RectangularH3.Packet.Overflow
