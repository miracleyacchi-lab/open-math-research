import TwoTicketMod186

namespace RectangularH3.SmallWide.Split186
open Matrix
noncomputable section

/-- A ticket records label selections and chart indices only, not an
independently chosen numerical specialization. -/
structure TicketChart (r b k : ℕ) where
  n : ℕ
  s : ℕ
  l : ℕ
  d : ℕ
  e : ℕ
  t : ℕ
  owner : Fin n → Fin r
  succ : Fin s → Fin r
  es : Fin b ≃ Fin s ⊕ Fin l
  ed : Fin n ≃ Fin l ⊕ Fin d
  et : Fin d ≃ Fin e ⊕ Fin k
  earlier : Fin e → Fin n
  core : Fin t → Fin n

def TicketChart.eval {R : Type*} [CommRing R] {r b k : ℕ}
    (C : TicketChart r b k) (Y : Matrix (Fin r) (Fin b) R) : Matrix (Fin k) (Fin b) R :=
  ticketRows Y C.owner C.succ C.es C.ed C.et C.earlier C.core

theorem TicketChart.eval_map {R U : Type*} [CommRing R] [CommRing U] {r b k : ℕ}
    (C : TicketChart r b k) (f : R →+* U) (Y : Matrix (Fin r) (Fin b) R) :
    (C.eval Y).map f = C.eval (Y.map f) :=
  ticketRows_map f Y C.owner C.succ C.es C.ed C.et C.earlier C.core

/-- All nested and pure rows and all three ambient charts are
evaluated from the same integer raw mark matrix. -/
theorem twoTicketShared_ZMod_surj {F : Type*} [Field F] [CharZero F]
    {p r b h w u k₁ k₂ : ℕ}
    (Y : Matrix (Fin r) (Fin b) ℤ) (receiver : Fin h → Fin r)
    (er : Fin b ≃ Fin h ⊕ Fin w) (pure : Fin u → Fin r)
    (C₁ : TicketChart r b k₁) (C₂ : TicketChart r b k₂)
    (order : Fin w ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂))
    (hd : (twoTicketSeat (Y.map (Int.castRingHom (ZMod p))) receiver er pure
      (C₁.eval (Y.map (Int.castRingHom (ZMod p))))
      (C₂.eval (Y.map (Int.castRingHom (ZMod p)))) order).det ≠ 0) :
    Function.Surjective
      (twoTicketSeat (Y.map (Int.castRingHom F)) receiver er pure
        (C₁.eval (Y.map (Int.castRingHom F)))
        (C₂.eval (Y.map (Int.castRingHom F))) order).mulVec := by
  rw [← TicketChart.eval_map, ← TicketChart.eval_map]
  apply twoTicketSeat_ZMod_surj (p:=p)
  rw [TicketChart.eval_map, TicketChart.eval_map]
  exact hd

#print axioms twoTicketShared_ZMod_surj
end
end RectangularH3.SmallWide.Split186
