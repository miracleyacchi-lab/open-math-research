import SixOneActualAllExteriorNumerator
import SixOneRawOwnerPairNumerator
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial
noncomputable section

def actualD1CompletedPhysical {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (i : Fin 3) (side : Bool) {P : Type}
    (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (p : D1PhysicalVar k s U → ℂ)
    (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v))))
    (Z : ActualD1Label k s → Fin (d1ActualThirdWidth U (d1ActualPacketTarget (i,side))) → ℂ)
    (w : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ) :
    let g := d1ActualPacketTarget (i,side)
    let u := actualD1EvenOwner i
    Matrix (Fin (d1ActualK k s g) × Fin (d1ActualThirdWidth U g))
      ((Fin (d1ActualM k s u) ⊕ P) ⊕ ActualD1ExteriorOther k s g u) ℂ :=
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  let Q := rawOwnerProjection (p ∘ Sum.inl) g (actualD1OwnerRow hk g)
  Matrix.fromCols
    (sourceOnlyPhysicalMatrix (fun r j => Q (Y u j).val r)
      (fun j => Z (actualD1SourceLabelEmbed k s i j)) ev
      (fun d j => actualD1SourceOmission hk hs i (ev d) (some j)) rate w)
    (Matrix.of fun r j => Q (Y j.1.val j.2).val r.1 *
      Z (actualD1ExteriorOtherEmbed k s g u j) r.2)

theorem actualD1CompletedPhysical_scale {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (i : Fin 3) (side : Bool) {P : Type} [Fintype P] [DecidableEq P]
    (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (p : D1PhysicalVar k s U → ℂ)
    (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v))))
    (Z : ActualD1Label k s → Fin (d1ActualThirdWidth U (d1ActualPacketTarget (i,side))) → ℂ)
    (w w' : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (c : P → ℂ) (hw : ∀ d j, w' d j = c d * w d j) :
    actualD1CompletedPhysical hk hs i side ev rate p Y Z w' =
      actualD1CompletedPhysical hk hs i side ev rate p Y Z w *
        Matrix.diagonal (Sum.elim (Sum.elim (fun _ => 1) c) (fun _ => 1)) := by
  classical
  ext r col
  rw [Matrix.mul_diagonal]
  rcases col with (j|d)|e
  · rw [show Sum.elim (Sum.elim (fun _ => (1:ℂ)) c) (fun _ => 1) (Sum.inl (Sum.inl j)) = 1 from rfl, mul_one]
    rfl
  · simp only [actualD1CompletedPhysical,Matrix.fromCols_apply_inl,sourceOnlyPhysicalMatrix,
      Matrix.fromCols_apply_inr,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,hw]
    rw [mul_right_comm]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [show Sum.elim (Sum.elim (fun _ => (1:ℂ)) c) (fun _ => 1) (Sum.inr e) = 1 from rfl, mul_one]
    rfl
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1CompletedPhysical_scale
