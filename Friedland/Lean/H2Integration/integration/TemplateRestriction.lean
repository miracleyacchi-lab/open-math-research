import SparseCore
/-! In the archived basis each nullspace column is supported on one
first-factor group. Therefore the Schur restriction need only be checked
once per template, before row selection and scaling. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open Matrix HeadCoreFiniteKernel LiteralParameterGlue
open _root_.Friedland.Word.Sparse
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6700
variable {a c n q t s r:ℕ}

theorem commute_basis (label:Fin c→Fin a) (slotOf:Fin n→Fin a)
    (K:Matrix (Fin c) (Fin n) F)
    (supp:∀ i j,label i≠slotOf j → K i j=0) (w:Fin a→F) :
    diagonal (w ∘ label) * K = K * diagonal (w ∘ slotOf) := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases he:label i=slotOf j
  · simp only [Function.comp_apply,he,mul_comm]
  · rw [supp i j he,mul_zero,zero_mul]

def restricted (slotOf:Fin n→Fin a) (weights:Fin q→Fin a→F)
    (S:Fin t→Matrix (Fin r) (Fin n) F) (template:Fin q→Fin t)
    (bot:Fin n→Fin q × Fin r) : Matrix (Fin n) (Fin n) F :=
  fun i j => S (template (bot i).1) (bot i).2 j * weights (bot i).1 (slotOf j)

theorem restriction_eq (label:Fin c→Fin a) (slotOf:Fin n→Fin a)
    (K:Matrix (Fin c) (Fin n) F)
    (supp:∀ i j,label i≠slotOf j → K i j=0)
    (weights:Fin q→Fin a→F) (C:Matrix (Fin s) (Fin c) F)
    (S:Fin t→Matrix (Fin r) (Fin c) F) (R:Fin t→Matrix (Fin r) (Fin n) F)
    (template:Fin q→Fin t) (bot:Fin n→Fin q × Fin r)
    (h:∀ i,Product (S i) K (R i)) :
    (reduced C (fun i => S (template i)*diagonal (weights i ∘ label))).submatrix
      (fun i => Sum.inr (bot i)) id * K = restricted slotOf weights R template bot := by
  ext i j
  change ((S (template (bot i).1)*diagonal (weights (bot i).1 ∘ label))*K) (bot i).2 j=_
  rw [Matrix.mul_assoc,commute_basis label slotOf K supp,← Matrix.mul_assoc,(h _).eq,
    Matrix.mul_diagonal]
  rfl
#print axioms restriction_eq

/-- One restriction certificate per template suffices for all scaled rows.
Neither the kernel columns nor the selected rows have to be reordered. -/
theorem via_templates (label:Fin c→Fin a) (slotOf:Fin n→Fin a)
    (K:Matrix (Fin c) (Fin n) F)
    (supp:∀ i j,label i≠slotOf j → K i j=0)
    (weights:Fin q→Fin a→F) (C:Matrix (Fin s) (Fin c) F)
    (S:Fin t→Matrix (Fin r) (Fin c) F) (R:Fin t→Matrix (Fin r) (Fin n) F)
    (template:Fin q→Fin t) (bot:Fin n→Fin q × Fin r)
    (h:∀ i,Product (S i) K (R i))
    (hu:InvertibleRows (restricted slotOf weights R template bot)) :
    InvertibleRows ((reduced C (fun i => S (template i)*diagonal (weights i ∘ label))).submatrix
      (fun i => Sum.inr (bot i)) id * K) := by
  rw [restriction_eq label slotOf K supp weights C S R template bot h]
  exact hu
#print axioms via_templates

end
end ResearchVerification.Friedland.SquareH2.PivotWitness
