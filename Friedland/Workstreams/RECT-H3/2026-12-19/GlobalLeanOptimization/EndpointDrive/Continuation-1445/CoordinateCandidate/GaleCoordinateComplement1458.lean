import D8GaleFactored1422

namespace RectangularH3.Gale
open Matrix
open scoped BigOperators

variable {Q W A B S : Type*} [Fintype A] [Fintype B] [Fintype Q] [Fintype W]
  [DecidableEq A] [DecidableEq B]

omit [Fintype Q] [Fintype W] in
/-- Integer points supported in two coordinate axes evaluate exactly one cell. -/
theorem pair_zero_on_coordinate_complement1458
    (e : Q ⊕ W ≃ B × A) (label : Q ⊕ S → A × B → ℤ)
    (hx : ∀ q i j, label (.inl q) (i,j) =
       if i = (e (.inl q)).2 ∧ j = (e (.inl q)).1 then 1 else 0)
    (x : Q ⊕ S → A → ℤ) (y : Q ⊕ S → B → ℤ)
    (hxy : ∀ r i j, x r i * y r j = label r (i,j))
    (V : B → A → GaleF1422) (hv : pairZero1422 x y V) :
    ∀ q, V (e (.inl q)).1 (e (.inl q)).2 = 0 := by
  intro q
  have h := hv (.inl q)
  simp only [Finset.mul_sum, ← mul_assoc] at h
  have hmul (j : B) (i : A) :
      (y (.inl q) j : GaleF1422) * (x (.inl q) i : GaleF1422) =
      if i = (e (.inl q)).2 ∧ j = (e (.inl q)).1 then 1 else 0 := by
    rw [mul_comm, ← Int.cast_mul, hxy, hx]
    split <;> simp
  simpa [hmul, ite_and, ite_mul] using h

omit [DecidableEq A] [DecidableEq B] in
/-- Reduce the original pair equations to the retained coordinates. -/
theorem pair_zero_on_support1458
    (e : Q ⊕ W ≃ B × A) (x : Q ⊕ S → A → ℤ) (y : Q ⊕ S → B → ℤ)
    (V : B → A → GaleF1422) (hv : pairZero1422 x y V)
    (hz : ∀ q, V (e (.inl q)).1 (e (.inl q)).2 = 0) :
    Matrix.mulVec (fun (s : S) (w : W) => (y (.inr s) (e (.inr w)).1 : GaleF1422) *
      (x (.inr s) (e (.inr w)).2 : GaleF1422) : Matrix S W GaleF1422)
      (fun w => V (e (.inr w)).1 (e (.inr w)).2) = 0 := by
  funext s
  let f (p : B × A) :=
    (y (.inr s) p.1 : GaleF1422) * (x (.inr s) p.2 : GaleF1422) * V p.1 p.2
  have hs : ∑ p : B × A, f p = 0 := by
    simpa [f,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc] using hv (.inr s)
  have he : ∑ r : Q ⊕ W, f (e r) = 0 := (e.sum_comp f).trans hs
  rw [Fintype.sum_sum_type] at he
  have hc (q : Q) : f (e (.inl q)) = 0 := by simp [f,hz]
  simpa [Matrix.mulVec,dotProduct, f, hc] using he

variable {G : Type*} [Fintype G]

omit [Fintype A] [Fintype B] [Fintype Q] [Fintype W] [DecidableEq A] [DecidableEq B] in
/-- Extend a reduced nullspace frame by literal zeros. -/
theorem extend_support_frame1458
    (e : Q ⊕ W ≃ B × A) (N : Matrix W G GaleF1422)
    (V : B → A → GaleF1422) (hz : ∀ q, V (e (.inl q)).1 (e (.inl q)).2 = 0)
    (z : G → GaleF1422)
    (hw : ∀ w, V (e (.inr w)).1 (e (.inr w)).2 = (N.mulVec z) w) :
    ∀ b a, V b a =
      Matrix.mulVec (fun c i => (e.symm c).elim (fun _ => 0) (fun w => N w i)
        : Matrix (B × A) G GaleF1422) z (b,a) := by
  intro b a
  change V (b,a).1 (b,a).2 = _
  generalize he : (b,a) = c
  obtain ⟨r,rfl⟩ := e.surjective c
  cases r with
  | inl q => simp [Matrix.mulVec,dotProduct, hz]
  | inr w => simpa [Matrix.mulVec,dotProduct] using hw w

#print axioms pair_zero_on_coordinate_complement1458
#print axioms pair_zero_on_support1458
#print axioms extend_support_frame1458
end RectangularH3.Gale
