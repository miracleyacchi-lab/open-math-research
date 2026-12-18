import TwoTicketNormalizedSeat188
import TwoTicketPhysicalOrigin188

/-! Step-local interfaces for the seven exact normalization checks.
No inverse of a symbolic or huge matrix needs to be constructed by Lean. -/
namespace RectangularH3.SmallWide.Split186

open Matrix RectangularH3.SmallWide.RepChart153
noncomputable section

structure CheckedNormalizedChart194 {F K N D : Type*} [Field F] [Fintype K] [DecidableEq K]
    (A : Matrix K N F) (e : N ≃ K ⊕ D) where
  upper : Matrix K D F
  norm : pivotLeft A e * upper = -pivotRight A e
  full : (pivotLeft A e).det ≠ 0

def CheckedNormalizedChart194.ofRightInverse {F K N D : Type*} [Field F]
    [Fintype K] [DecidableEq K] (A : Matrix K N F) (e : N ≃ K ⊕ D)
    (upper : Matrix K D F) (inv : Matrix K K F)
    (norm : pivotLeft A e * upper = -pivotRight A e)
    (invCheck : pivotLeft A e * inv = 1) : CheckedNormalizedChart194 A e :=
  ⟨upper,norm,det_ne_of_rightInverse invCheck⟩

variable {F : Type*} [Field F] {r b h w u k₁ k₂ : ℕ}

structure CheckedTicketCharts194 {k : ℕ} (Y : Matrix (Fin r) (Fin b) F)
    (C : TicketChart r b k) where
  succ : CheckedNormalizedChart194 (Y.submatrix C.succ id) C.es
  donor : CheckedNormalizedChart194
    (Y.submatrix C.owner id * normalizedFrame C.es succ.upper)ᵀ C.ed
  tail : CheckedNormalizedChart194
    ((normalizedFrame C.ed donor.upper).submatrix C.earlier id) C.et

def CheckedTicketCharts194.rows {k : ℕ} {Y : Matrix (Fin r) (Fin b) F}
    {C : TicketChart r b k} (D : CheckedTicketCharts194 Y C) : Matrix (Fin k) (Fin b) F :=
  ((normalizedFrame C.ed D.donor.upper).submatrix C.core id *
    normalizedFrame C.et D.tail.upper)ᵀ * Y.submatrix (C.owner ∘ C.core) id

theorem CheckedTicketCharts194.readback {k : ℕ} {Y : Matrix (Fin r) (Fin b) F}
    {C : TicketChart r b k} (D : CheckedTicketCharts194 Y C) :
    ∃ q : F, q ≠ 0 ∧ C.eval Y = q • D.rows :=
  ticketRows_normalized Y C.owner C.succ C.es C.ed C.et C.earlier C.core
    D.succ.upper D.donor.upper D.tail.upper D.succ.norm D.succ.full
    D.donor.norm D.donor.full D.tail.norm D.tail.full

/-- One reusable proof binds the final exact normalized matrix to the
literal two-ticket seat. All three local charts of either ticket and
the receiving chart are indexed by the same original matrix Y. -/
theorem rank_of_checked_overlap194
    (Y : Matrix (Fin r) (Fin b) F) (receiver : Fin h → Fin r)
    (er : Fin b ≃ Fin h ⊕ Fin w) (pure : Fin u → Fin r)
    (C₁ : TicketChart r b k₁) (C₂ : TicketChart r b k₂)
    (order : Fin w ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂))
    (recv : CheckedNormalizedChart194 (Y.submatrix receiver id) er)
    (D₁ : CheckedTicketCharts194 Y C₁) (D₂ : CheckedTicketCharts194 Y C₂)
    (A : Matrix (Fin w) (Fin w) F) (hA : A.det ≠ 0)
    (readback : A = normalizedSeat Y er pure D₁.rows D₂.rows order recv.upper) :
    (twoTicketSeat Y receiver er pure (C₁.eval Y) (C₂.eval Y) order).det ≠ 0 := by
  obtain ⟨α,hα,hr₁⟩ := D₁.readback
  obtain ⟨β,hβ,hr₂⟩ := D₂.readback
  refine twoTicketSeat_det_ne_of_normalized Y receiver er pure
    (C₁.eval Y) D₁.rows (C₂.eval Y) D₂.rows order recv.upper recv.norm recv.full
    α β hα hβ hr₁ hr₂ A hA (fun _ => 1) ?_
  intro i j
  rw [one_mul,readback]

#print axioms rank_of_checked_overlap194
end
end RectangularH3.SmallWide.Split186
