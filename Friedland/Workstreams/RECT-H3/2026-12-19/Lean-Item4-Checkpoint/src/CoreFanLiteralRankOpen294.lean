import CoreFanLiteralDefect293
import CoreFanMotionLift286
import ContactOpen

/-! The maximal-rank condition is not merely attained at some possibly
exceptional marks: it holds on a nonempty principal open in the full
literal space of all three families of mark coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section

theorem fan_generic_poly_rank294 {I J σ : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ) :
    Generic fun t => (A.map (eval z)).rank ≤ (A.map (eval t)).rank := by
  classical
  let Az := A.map (eval z)
  obtain ⟨P,Q,h⟩ := RectangularH3.Projective.MotionLift.range_compression131 Az
  let N := P.map C * A * Q.map C
  have he (t : σ → ℂ) : eval t N.det = (P * A.map (eval t) * Q).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    unfold N
    rw [Matrix.map_mul, Matrix.map_mul]
    have hp : (P.map C).map (eval t) = P := by ext i j; simp
    have hq : (Q.map C).map (eval t) = Q := by ext i j; simp
    rw [hp,hq]
  have hn : eval z N.det ≠ 0 := by rw [he,h,Matrix.det_one]; exact one_ne_zero
  refine ⟨N.det, fun h0 => hn (by rw [h0,map_zero]), fun t ht => ?_⟩
  have hR := Matrix.rank_of_det_ne_zero (he t ▸ ht)
  rw [Fintype.card_fin] at hR
  exact hR.ge.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

def literalMarkOf294 {a b c r : ℕ} (u : Arm293 a b c r → ℂ) : Mark293 a b c r :=
  ⟨fun t i => u (t,.inl i), fun t j => u (t,.inr (.inl j)),
    fun t k => u (t,.inr (.inr k))⟩

def literalMarkPack294 {a b c r : ℕ} (m : Mark293 a b c r) : Arm293 a b c r → ℂ :=
  fun p => match p.2 with
    | .inl i => m.x p.1 i
    | .inr (.inl j) => m.y p.1 j
    | .inr (.inr k) => m.z p.1 k

theorem literalMarkOf_pack294 {a b c r : ℕ} (m : Mark293 a b c r) :
    literalMarkOf294 (literalMarkPack294 m) = m := by cases m; rfl

def literalJacPoly294 (a b c r : ℕ) :
    Matrix (Arm293 a b c r) (Fiber293 a b c) (MvPolynomial (Arm293 a b c r) ℂ) :=
  Matrix.of fun p q =>
    match p.2 with
    | .inl i => if i=q.1.1 then X (p.1,.inr (.inl q.1.2)) * X (p.1,.inr (.inr q.2)) else 0
    | .inr (.inl j) => if j=q.1.2 then X (p.1,.inl q.1.1) * X (p.1,.inr (.inr q.2)) else 0
    | .inr (.inr k) => if k=q.2 then X (p.1,.inl q.1.1) * X (p.1,.inr (.inl q.1.2)) else 0

theorem eval_literalJac294 {a b c r : ℕ} (u : Arm293 a b c r → ℂ) :
    (literalJacPoly294 a b c r).map (eval u) = literalJac293 (literalMarkOf294 u) := by
  ext ⟨t,p⟩ q
  rcases p with p | (p | p) <;>
    simp only [Matrix.map_apply,literalJacPoly294,literalJac293,Matrix.of_apply,literalMarkOf294] <;>
    split_ifs <;> simp

theorem fan_generic_literal_defect294 {a b c r : ℕ} (h : ¬ ComplexSpan a b c r) :
    ∃ d : ℕ, d < Fintype.card (Fiber293 a b c) ∧
      Generic fun u : Arm293 a b c r → ℂ => (literalJac293 (literalMarkOf294 u)).rank = d := by
  obtain ⟨m,_,_,_,_,hmax,_⟩ := literal_max_defect293 h
  refine ⟨(literalJac293 m).rank, ?_, ?_⟩
  · apply lt_of_le_of_ne (Matrix.rank_le_card_width _)
    intro he
    exact h (literal_span_iff293.mpr ⟨m,he⟩)
  · apply (fan_generic_poly_rank294 (literalJacPoly294 a b c r) (literalMarkPack294 m)).mono
    intro u hle
    rw [eval_literalJac294,eval_literalJac294,literalMarkOf_pack294] at hle
    exact (hmax _).antisymm hle

/-- A guard imposed on the actual mark coordinates does not force a
change to an unrelated configuration: it meets the literal defect stratum. -/
theorem fan_literal_defect_meets_guard294 {a b c r : ℕ}
    (h : ¬ ComplexSpan a b c r) {P : (Arm293 a b c r → ℂ) → Prop}
    (hP : Generic P) :
    ∃ (u : Arm293 a b c r → ℂ) (d : ℕ),
      P u ∧ d < Fintype.card (Fiber293 a b c) ∧
      (literalJac293 (literalMarkOf294 u)).rank = d ∧
      ∀ m : Mark293 a b c r, (literalJac293 m).rank ≤ d := by
  obtain ⟨m,_,_,_,_,hmax,_⟩ := literal_max_defect293 h
  let J := literalJacPoly294 a b c r
  have hGeneric : Generic (fun u : Arm293 a b c r → ℂ =>
      (literalJac293 (literalMarkOf294 u)).rank = (literalJac293 m).rank) := by
    apply (fan_generic_poly_rank294 J (literalMarkPack294 m)).mono
    intro u hu
    change ((literalJacPoly294 a b c r).map (eval (literalMarkPack294 m))).rank ≤
      ((literalJacPoly294 a b c r).map (eval u)).rank at hu
    rw [eval_literalJac294,eval_literalJac294,literalMarkOf_pack294] at hu
    exact (hmax _).antisymm hu
  obtain ⟨u,hu,hEq⟩ := (hP.and hGeneric).nonempty
  refine ⟨u,(literalJac293 m).rank,hu,?_,hEq,hmax⟩
  apply lt_of_le_of_ne (Matrix.rank_le_card_width _)
  intro he
  exact h (literal_span_iff293.mpr ⟨m,he⟩)

#print axioms fan_literal_defect_meets_guard294
#print axioms fan_generic_poly_rank294
#print axioms fan_generic_literal_defect294
end
end RectangularH3.FortyEight.SmallWide
