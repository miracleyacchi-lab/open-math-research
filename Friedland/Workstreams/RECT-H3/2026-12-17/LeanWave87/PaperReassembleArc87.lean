import PaperSchurOnArc83

namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial
variable {K P F R J I : Type*} [Field K] [Infinite K] [Fintype P] [DecidableEq P]
  [Fintype F] [Fintype R]

/-- Reassemble the polynomial kernel section in physical coordinates. -/
theorem reassemble_constant_rank_arc87 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X]) (e : I ≃ P ⊕ F)
    (hA : (jet0Mat83 A).det ≠ 0)
    (hr : ∀ t : K, A.det.eval t ≠ 0 →
      finrank K (LinearMap.range (blockMap83 (A.map (evalRingHom t)) (B.map (evalRingHom t))
        (C₁.map (evalRingHom t)) (D.map (evalRingHom t)))) ≤ Fintype.card P)
    (p₀ p₁ : Matrix P J K) (q₀ q₁ : Matrix F J K)
    (h0 : jet0Mat83 A*p₀+jet0Mat83 B*q₀=0)
    (h1 : jet1Mat83 A*p₀+jet0Mat83 A*p₁+(jet1Mat83 B*q₀+jet0Mat83 B*q₁)=0) :
    ∃ X : Matrix I J K[X],
      A*(X.submatrix (fun p => e.symm (Sum.inl p)) id)+B*(X.submatrix (fun q => e.symm (Sum.inr q)) id)=0 ∧
      C₁*(X.submatrix (fun p => e.symm (Sum.inl p)) id)+D*(X.submatrix (fun q => e.symm (Sum.inr q)) id)=0 ∧
      (∀ i j, jet0Mat83 X i j=Sum.elim (fun p => p₀ p j) (fun q => q₀ q j) (e i)) ∧
      (∀ i j, jet1Mat83 X i j=Sum.elim (fun p => p₁ p j) (fun q => q₁ q j) (e i)) := by
  obtain ⟨p,q,hT,hB,hp0,hp1,hq0,hq1⟩ :=
    realize_constant_rank_arc83 A B C₁ D hA hr p₀ p₁ q₀ q₁ h0 h1
  let X : Matrix I J K[X] := Matrix.of fun i j => Sum.elim (fun k => p k j) (fun k => q k j) (e i)
  have hp : X.submatrix (fun k => e.symm (Sum.inl k)) id=p := by
    ext i j
    simp [X,Matrix.submatrix_apply]
  have hq : X.submatrix (fun k => e.symm (Sum.inr k)) id=q := by
    ext i j
    simp [X,Matrix.submatrix_apply]
  refine ⟨X,by rwa [hp,hq],by rwa [hp,hq],?_,?_⟩
  · intro i j
    change (Sum.elim (fun k => p k j) (fun k => q k j) (e i)).eval 0 = _
    cases he : e i with
    | inl k => exact congrArg (fun M : Matrix P J K => M k j) hp0
    | inr k => exact congrArg (fun M : Matrix F J K => M k j) hq0
  · intro i j
    change (Sum.elim (fun k => p k j) (fun k => q k j) (e i)).derivative.eval 0 = _
    cases he : e i with
    | inl k => exact congrArg (fun M : Matrix P J K => M k j) hp1
    | inr k => exact congrArg (fun M : Matrix F J K => M k j) hq1

#print axioms reassemble_constant_rank_arc87
end RectangularH3.Paper
