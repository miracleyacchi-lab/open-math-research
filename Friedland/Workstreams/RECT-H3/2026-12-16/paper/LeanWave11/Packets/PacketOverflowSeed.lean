import PacketOverflowCleared

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {W : Type*} {n b c k l m f : ℕ}
abbrev Split (W : Type*) (n b c : ℕ) := W ⊕ Exterior n b c

/-- The exterior columns use the original free factor coordinates.
All matrices and determinants are functions of only pivot coordinates. -/
def splitNumerator (A : Matrix (Fin k) (Fin b) (MvPolynomial W ℂ))
    (B : Matrix (Fin l ⊕ Fin m) (Fin c) (MvPolynomial W ℂ)) :
    Raw n k l m → MvPolynomial (Split W n b c) ℂ
  | (t,.inl j) => ∑ v, rename Sum.inl (A j v) * X (.inr (t,.inl v))
  | (t,.inr j) => ∑ v, rename Sum.inl (B j v) * X (.inr (t,.inr v))

theorem split_value (A : Matrix (Fin k) (Fin b) (MvPolynomial W ℂ))
    (B : Matrix (Fin l ⊕ Fin m) (Fin c) (MvPolynomial W ℂ))
    (P Q : MvPolynomial W ℂ) (w : W → ℂ)
    (e : Exterior n b c → ℂ) (t : Raw n k l m) :
    normalize (splitNumerator A B) (rename Sum.inl P) (rename Sum.inl Q) (Sum.elim w e) t =
      eval e (coordinates
        ((A.map (eval w)).map (fun z => z / eval w P))
        ((B.map (eval w)).map (fun z => z / eval w Q)) t) := by
  rcases t with ⟨t,i⟩
  rcases i with i|i <;>
    simp [normalize,splitNumerator,coordinates,eval_rename,map_sum,Matrix.map_apply,
      div_eq_mul_inv,Finset.sum_mul,mul_right_comm,Function.comp_def]

/-- For one test choose its own pivot seed and its own exterior basis
specialization; the resulting condition is a principal open on the original
shared coordinates, ready for intersection with other tests. -/
theorem split_moving (A : Matrix (Fin k) (Fin b) (MvPolynomial W ℂ))
    (B : Matrix (Fin l ⊕ Fin m) (Fin c) (MvPolynomial W ℂ))
    (D : Fin f → Fin k → Fin m → MvPolynomial W ℂ) (P Q S : MvPolynomial W ℂ)
    (u : Fin f → Fin k) (v : Fin f → Fin m) (w : W → ℂ)
    (hP : eval w P ≠ 0) (hQ : eval w Q ≠ 0) (hS : eval w S ≠ 0)
    (hA : Function.Surjective ((A.map (eval w)).map (fun z => z / eval w P)).mulVec)
    (hB : Function.Surjective ((B.map (eval w)).map (fun z => z / eval w Q)).mulVec)
    (hD : Function.Surjective
      (Matrix.of (fun i j => eval w (D i (u j) (v j)) / eval w S)).mulVec)
    (hn : k*l+f≤n) :
    Chart (fun p : Split W n b c → ℂ =>
      let S₀ := fun F : MvPolynomial W ℂ => eval p (rename Sum.inl F)
      S₀ P ≠ 0 ∧ S₀ Q ≠ 0 ∧ S₀ S ≠ 0 ∧
        Function.Surjective ((tests (fun i j p' => S₀ (D i j p') / S₀ S)).map
          (eval (normalize (splitNumerator A B) (rename Sum.inl P) (rename Sum.inl Q) p))).mulVec) := by
  let G (i : Fin f) (j : Fin k) (p : Fin m) := eval w (D i j p) / eval w S
  obtain ⟨seed,hseed⟩ := (exterior_chart G u v hD hn).ex
  obtain ⟨e,he⟩ := coordinates_surj _ _ hA hB seed
  apply substituted_rank _ _ _ _ _ (Sum.elim w e)
  · simpa [eval_rename,Function.comp_def] using hP
  · simpa [eval_rename,Function.comp_def] using hQ
  · simpa [eval_rename,Function.comp_def] using hS
  · have he' : normalize (splitNumerator A B) (rename Sum.inl P) (rename Sum.inl Q)
        (Sum.elim w e) = seed := by
      funext t
      exact (split_value A B P Q w e t).trans (congrFun he t)
    rw [he']
    simpa [G,eval_rename,Function.comp_def] using hseed

/-- The seed surjectivities for the exterior columns now follow from
two honest full frames, with rows selected by the desired quotient and
incoming-slot indices. Only the coefficient minor remains to be tested. -/
theorem frame_moving (A : Matrix (Fin b) (Fin b) (MvPolynomial W ℂ))
    (B : Matrix (Fin c) (Fin c) (MvPolynomial W ℂ))
    (e : Fin k ↪ Fin b) (e' : Fin l ⊕ Fin m ↪ Fin c)
    (D : Fin f → Fin k → Fin m → MvPolynomial W ℂ) (S : MvPolynomial W ℂ)
    (u : Fin f → Fin k) (v : Fin f → Fin m) (w : W → ℂ)
    (hA : eval w A.det ≠ 0) (hB : eval w B.det ≠ 0) (hS : eval w S ≠ 0)
    (hD : Function.Surjective
      (Matrix.of (fun i j => eval w (D i (u j) (v j)) / eval w S)).mulVec)
    (hn : k*l+f≤n) :
    Chart (fun p : Split W n b c → ℂ =>
      let S₀ := fun F : MvPolynomial W ℂ => eval p (rename Sum.inl F)
      S₀ A.det ≠ 0 ∧ S₀ B.det ≠ 0 ∧ S₀ S ≠ 0 ∧
        Function.Surjective ((tests (fun i j p' => S₀ (D i j p') / S₀ S)).map
          (eval (normalize (splitNumerator (projection e A) (projection e' B))
            (rename Sum.inl A.det) (rename Sum.inl B.det) p))).mulVec) :=
  split_moving _ _ D A.det B.det S u v w hA hB hS
    (projection_surjective e A w hA) (projection_surjective e' B w hB) hD hn

#print axioms split_moving
#print axioms frame_moving
end
end RectangularH3.Packet.Overflow
