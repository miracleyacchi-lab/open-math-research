import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/- Literal V24 Q block layout, no rank assertion. One actual marked
   product per first k block, no marked product in other blocks.
   Ordinary and unmarked-coordinate labels are genuine dependent sums. -/
namespace RectangularH3.FAOriginalQR2039
open scoped BigOperators
noncomputable section

abbrev QRBlock (k u : ℕ) := Fin k ⊕ Fin u

def qrMarked2039 {k u : ℕ} : QRBlock k u → ℕ
  | .inl _ => 1
  | .inr _ => 0

structure QRLayout2039 (a b r k u : ℕ) where
  width : QRBlock k u → ℕ
  height : QRBlock k u → ℕ
  width_pos : ∀ i, 0 < width i
  fit : ∀ i, height i + qrMarked2039 i ≤ a * width i
  hwidth : ∑ i, width i = b
  hheight : ∑ i, height i = a*b-r
  hB : ∑ i, (width i - qrMarked2039 i) = b-k
  hO : ∑ i, (a*width i-height i-qrMarked2039 i) = r-k
  ka : k ≤ a
  kb : k ≤ b
  kr : k ≤ r

variable {a b r k u : ℕ} (L : QRLayout2039 a b r k u)

abbrev qrBLabels2039 := Σ i : QRBlock k u, Fin (L.width i - qrMarked2039 i)
abbrev qrOrdLabels2039 := Σ i : QRBlock k u, Fin (a*L.width i-L.height i-qrMarked2039 i)

/-- Finiteness and cardinalities are literal actual coordinate counts,
    with the single fixed marked coordinate excluded, never an extra
    freely independent ordinary label. -/
theorem qrBLabels_card2039 : Fintype.card (qrBLabels2039 L) = b-k := by
  simpa [qrBLabels2039, Fintype.card_sigma] using L.hB

theorem qrOrdLabels_card2039 : Fintype.card (qrOrdLabels2039 L) = r-k := by
  simpa [qrOrdLabels2039, Fintype.card_sigma] using L.hO

noncomputable def qrBFreeE2039 : Fin (b-k) ≃ qrBLabels2039 L :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,qrBLabels_card2039])

noncomputable def qrAxisAE2039 : Fin k ⊕ Fin (a-k) ≃ Fin a :=
  Fintype.equivOfCardEq (by have h:=L.ka; simp; omega)

noncomputable def qrAxisBE2039 : Fin k ⊕ Fin (b-k) ≃ Fin b :=
  Fintype.equivOfCardEq (by have h:=L.kb; simp; omega)

noncomputable def qrTagE2039 : Fin k ⊕ qrOrdLabels2039 L ≃ Fin r :=
  Fintype.equivOfCardEq (by have h:=L.kr; rw [Fintype.card_sum, Fintype.card_fin, qrOrdLabels_card2039, Fintype.card_fin]; omega)

/-- Actual block of a B coordinate: use the actual marked row/column
    split equivalence; each marked B label is in its own first block. -/
def qrBlockB2039 (j : Fin b) : QRBlock k u :=
  match (qrAxisBE2039 L).symm j with
  | .inl i => .inl i
  | .inr v => (qrBFreeE2039 L v).1

def qrBlockO2039 (o : qrOrdLabels2039 L) : QRBlock k u := o.1

def qrBlockR2039 (j : Fin r) : QRBlock k u :=
  match (qrTagE2039 L).symm j with
  | .inl i => .inl i
  | .inr o => o.1

theorem qrBlockB_mark2039 (i : Fin k) :
    qrBlockB2039 L (qrAxisBE2039 L (.inl i)) = .inl i := by
  simp [qrBlockB2039]

theorem qrBlockB_free2039 (v : Fin (b-k)) :
    qrBlockB2039 L (qrAxisBE2039 L (.inr v)) = (qrBFreeE2039 L v).1 := by
  simp [qrBlockB2039]

theorem qrBlockR_mark2039 (i : Fin k) :
    qrBlockR2039 L (qrTagE2039 L (.inl i)) = .inl i := by
  simp [qrBlockR2039]

theorem qrBlockR_ord2039 (o : qrOrdLabels2039 L) :
    qrBlockR2039 L (qrTagE2039 L (.inr o)) = qrBlockO2039 L o := by
  simp [qrBlockR2039, qrBlockO2039]

#print axioms qrBLabels_card2039
#print axioms qrOrdLabels_card2039
#print axioms qrBFreeE2039
#print axioms qrAxisAE2039
#print axioms qrAxisBE2039
#print axioms qrTagE2039
#print axioms qrBlockB_mark2039
#print axioms qrBlockB_free2039
#print axioms qrBlockR_mark2039
#print axioms qrBlockR_ord2039
end
end RectangularH3.FAOriginalQR2039
