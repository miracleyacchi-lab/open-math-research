import PairedSeatOpens187
import PairedUnitOrigin186

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split186
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}
variable (R : (Σ i,Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a))
  (D : SplitAddress a r) (F : MidFrames b M) (g : Fin a)
  (mark : Fin (b-M g) → Fin r)

/-- One seat, with both the local symbol and its all-chart geometric
interpretation; the third labels are supplied by the external roster. -/
structure PhysicalMiddleSeat where
  matrix : Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ)
  rows : (RawVar r b → ℂ) → Fin (b-M g) → Coords b
  rank : ∃ x : RawVar r b → ℂ, Function.Surjective ((matrix.map (eval x)).mulVec)
  project : ∀ x, ChartsAt R next F x → ∀ j,
    vecMul (rows x j) (middleChart R F x g) = (matrix.map (eval x)).col j
  origin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c),
    ChartsAt R next F x → ∀ j,
    box (axis g) (rows x j) (z (mark j)) ∈ sameRaw R next D (middleRaw x) z

theorem paired_certificate_of_physical_seats
    (nf : ∀ i, next i≠i)
    (T : Fin (thirdDim M next g) ⊕ Fin (c-thirdDim M next g) ≃ Fin c)
    (label : Fin (c-thirdDim M next g) → Fin (b-M g) → Fin r)
    (slot : Fin r → Fin (c-thirdDim M next g))
    (size : ∀ i, b-M (next i)≤M i)
    (outside : ∀ s j, (R.symm (label s j)).1≠g ∧
      (R.symm (label s j)).1≠next.symm g)
    (fits : ∀ s j, slot (label s j)=s)
    (P : ∀ s, PhysicalMiddleSeat (c:=c) R next D F g (label s)) :
    Nonempty (PairedReceiptCertificate (b:=b) (c:=c) R next D g) := by
  refine paired_certificate_of_seats R next nf D g F T (fun s => (P s).matrix)
    label (Equiv.refl _) slot size outside fits
    (common_matrix_rank _ fun s => (P s).rank) (fun x s => (P s).rows x) ?_ ?_
  · exact fun x hx s => (P s).project x hx
  · exact fun x q hx s => (P s).origin x (fun i l => q (i,l)) hx

#print axioms paired_certificate_of_physical_seats
end
end RectangularH3.SmallWide.Paired186
