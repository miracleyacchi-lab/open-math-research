import PairedTwoTicketSymbol194
import PairedTicketGeometry194

/-! The only non-arithmetic input to a concrete overlap is rank of the
literal residue matrix. One generic wrapper checks both actual masked
origins and the projected middle matrix on the catalog configuration. -/
namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split153
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153
noncomputable section

variable {a b c r u k₁ k₂ : ℕ} {M W T : Fin a → ℕ} {g : Fin a}
variable (R : (Σ i, Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a))
variable (P : ∀ i, Fin (M i) → Fin a) (F : MidFrames b M)

def concreteOverlap194
    (i₁ i₂ : Fin a) (h₁ : Fin (T i₁)) (h₂ : Fin (T i₂))
    (hs₁ : M (next i₁) ≤ b) (hs₂ : M (next i₂) ≤ b)
    (hw₁ : W i₁ + T i₁ ≤ M i₁) (hw₂ : W i₂ + T i₂ ≤ M i₂)
    (hd₁ : (b - M (next i₁)) + (h₁.val+k₁) = M i₁)
    (hd₂ : (b - M (next i₂)) + (h₂.val+k₂) = M i₂)
    (paint₁ : P i₁ (tailTicketEvaluation hw₁ h₁)=g)
    (paint₂ : P i₂ (tailTicketEvaluation hw₂ h₂)=g)
    (pure : Fin u → Fin r)
    (order : Fin (b-M g) ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂))
    (mark : Fin (b-M g) → Fin r)
    (third₁ : ∀ j t, order j = .inr (.inl t) → mark j = lab R i₁ (tailTicketEvaluation hw₁ h₁))
    (third₂ : ∀ j t, order j = .inr (.inr t) → mark j = lab R i₂ (tailTicketEvaluation hw₂ h₂))
    (rawOrigin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      ∀ j t, order j = .inl t →
      box (axis g) (middleRaw x (pure t)) (z (mark j)) ∈
        sameRaw R next (withSplitAddress R W T P) (middleRaw x) z)
    {p : ℕ} (Y : Matrix (Fin r) (Fin b) ℤ)
    (rank : let C₁ := catalogTicketChart194 R next i₁ h₁ k₁ hs₁ hw₁ hd₁
      let C₂ := catalogTicketChart194 R next i₂ h₂ k₂ hs₂ hw₂ hd₂
      let y := Y.map (Int.castRingHom (ZMod p))
      (twoTicketSeat y (lab R g) (F g).symm pure (C₁.eval y) (C₂.eval y) order).det ≠ 0) :
    PhysicalMiddleSeat (c:=c) R next (withSplitAddress R W T P) F g mark := by
  let C₁ := catalogTicketChart194 R next i₁ h₁ k₁ hs₁ hw₁ hd₁
  let C₂ := catalogTicketChart194 R next i₂ h₂ k₂ hs₂ hw₂ hd₂
  let Q₁ := ticketSuccessorGate194 C₁
  let Q₂ := ticketSuccessorGate194 C₂
  have hQ₁ : Q₁ ≠ 0 := ticketSuccessorGate_ne194 C₁ (lab R (next i₁)).injective
  have hQ₂ : Q₂ ≠ 0 := ticketSuccessorGate_ne194 C₂ (lab R (next i₂)).injective
  refine twoTicketPhysical194 R F pure C₁ C₂ order next (withSplitAddress R W T P) mark
    Y rank (Q₁*Q₂) (mul_ne_zero hQ₁ hQ₂) ?_
  intro x z hx hQ j
  rw [map_mul] at hQ
  have h1 : (pivotLeft (labels (middleRaw x) C₁.succ) C₁.es).det ≠ 0 := by
    rw [←ticketSuccessorGate_eval194]
    exact left_ne_zero_of_mul hQ
  have h2 : (pivotLeft (labels (middleRaw x) C₂.succ) C₂.es).det ≠ 0 := by
    rw [←ticketSuccessorGate_eval194]
    exact right_ne_zero_of_mul hQ
  change box (axis g)
    (fun l => (Matrix.fromRows ((Matrix.of (middleRaw x)).submatrix pure id)
      (Matrix.fromRows (C₁.eval (Matrix.of (middleRaw x))) (C₂.eval (Matrix.of (middleRaw x)))))
      (order j) l) (z (mark j)) ∈ _
  rcases he : order j with t | (t | t)
  · exact rawOrigin x z hx j t he
  · rw [third₁ j t he]
    exact catalogTicket_origin194 R next P i₁ g h₁ k₁ hs₁ hw₁ hd₁ paint₁ (middleRaw x) z t h1
  · rw [third₂ j t he]
    exact catalogTicket_origin194 R next P i₂ g h₂ k₂ hs₂ hw₂ hd₂ paint₂ (middleRaw x) z t h2

#print axioms concreteOverlap194
end
end RectangularH3.SmallWide.Paired186
