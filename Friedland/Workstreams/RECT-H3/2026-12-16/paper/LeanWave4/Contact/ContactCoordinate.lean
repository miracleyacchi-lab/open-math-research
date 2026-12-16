import ContactConormal

namespace RectangularH3.Contact

variable {K A B T : Type*} [Field K] [DecidableEq A] [DecidableEq B]
  [Fintype A] [Fintype B] [Fintype T]

/-- No rank hypothesis in this explicit marked-coordinate branch.
The required conormal evaluations are stated as literal contractions. -/
theorem coordinate_conormal_direct (d : T ↪ A) (e : T ↪ B)
    (u : T → A → K) (v : T → B → K)
    (hk : ∀ i j : T, conormalTest (crossCoordConormal d e i)
      (fullLift d e i (u i) (v i)) j = 0)
    (hdiag : ∀ i, u i (d i) = 0 ∧ v i (e i) = 0)
    (h : ∀ a b, (∀ i, a ≠ d i ∨ b ≠ e i) →
      (∑ k, fullLift d e k (u k) (v k)) (a,b) = 0) :
    u = 0 ∧ v = 0 :=
  conormal_direct_first d e (crossCoordConormal d e) u v hk hdiag h
    (crossCoord_separates d e)

#print axioms coordinate_conormal_direct

omit [Fintype A] [Fintype B] [Fintype T] in
theorem fullLift_is_literal_tangent (d : T ↪ A) (e : T ↪ B) (i : T)
    (u : A → K) (v : B → K) (a : A) (b : B) :
    fullLift d e i u v (a,b) =
      u a * (if b = e i then 1 else 0) + (if a = d i then 1 else 0) * v b := by
  simp [fullLift,mul_ite,ite_mul]

#print axioms fullLift_is_literal_tangent
end RectangularH3.Contact
