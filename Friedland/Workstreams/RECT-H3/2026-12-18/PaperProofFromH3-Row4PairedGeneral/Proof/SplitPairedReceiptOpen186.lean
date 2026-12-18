import SplitGeneralReceiverOpen186

namespace RectangularH3.SmallWide.Split186
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154

noncomputable section

/-- One shared middle-plus-third raw coordinate system for an arbitrary
paired format. -/
abbrev PairedRawVars (r b c : ℕ) := (Fin r × Fin b) ⊕ (Fin r × Fin c)

def pairedRawMiddle {r b c : ℕ} (p : PairedRawVars r b c → ℂ) : ListOf r b :=
  fun i j => p (Sum.inl (i,j))

def pairedRawThird {r b c : ℕ} (p : PairedRawVars r b c → ℂ) : ListOf r c :=
  fun i j => p (Sum.inr (i,j))

variable {a b c r : ℕ} {M : Fin a → ℕ}
variable (roster : (Σ g, Fin (M g)) ≃ Fin r)
variable (next : Equiv.Perm (Fin a)) (D : SplitAddress a r)

/-- A receipt's square or rectangular rank matrix can use its own
finite row and column index sets. Its arbitrary-point readback uses
the common middle and third polynomial variables. -/
abbrev PairedReceiptCertificate (g : Fin a) :=
  ReceiverPolynomialCertificate roster next D
    (pairedRawMiddle (r:=r) (b:=b) (c:=c))
    (pairedRawThird (r:=r) (b:=b) (c:=c)) g

def pairedReceiptCertificate_of_matrix {g : Fin a}
    {I J : Type} [Fintype I] [Fintype J]
    (W : Matrix I J (MvPolynomial (PairedRawVars r b c) ℂ))
    (chart : MvPolynomial (PairedRawVars r b c) ℂ) (hchart : chart ≠ 0)
    (hl : ∃ p : PairedRawVars r b c → ℂ, Function.Surjective ((W.map (eval p)).mulVec))
    (hr : ∀ p : PairedRawVars r b c → ℂ, eval p chart ≠ 0 →
      Function.Surjective ((W.map (eval p)).mulVec) →
      Nonempty (ReceiverReady roster next D (pairedRawMiddle p) (pairedRawThird p) g)) :
    PairedReceiptCertificate (b:=b) (c:=c) roster next D g where
  Rows := I
  Cols := J
  rowsFinite := inferInstance
  colsFinite := inferInstance
  matrix := W
  chart := chart
  chart_ne := hchart
  local_rank := hl
  readback := hr

theorem grid_of_paired_receipt_certificates
    (h : ∀ g, Nonempty (PairedReceiptCertificate (b:=b) (c:=c) roster next D g)) :
    GridSpan a b c r :=
  grid_of_receiver_polynomial_certificates roster next D pairedRawMiddle pairedRawThird h

#print axioms grid_of_paired_receipt_certificates
end
end RectangularH3.SmallWide.Split186
