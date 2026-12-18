import PairedUnitGeometry186

namespace RectangularH3.SmallWide.Paired186
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
noncomputable section

variable {a b c r : ℕ} {M W T : Fin a → ℕ} {next : Equiv.Perm (Fin a)}
variable (R : (Σ i, Fin (M i)) ≃ Fin r) (P : ∀ i, Fin (M i) → Fin a)

/-- Typed labels refer to the actual marks, not to an abstract matrix
with the same numerical shape. A unit column varies in the first
factor, or comes from a selected original core/tail mixed row. -/
inductive UnitOrigin : Fin a → Fin r → Fin r → Prop where
  | ordinary (g : Fin a) (p : Fin r) : UnitOrigin g p p
  | coreRow (g : Fin a) (q : CoreBand b M next W T) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
      P q.owner (min (coreEval q v) (coreSelected q v j))=g →
      UnitOrigin g (lab R q.owner (coreSelected q v j)) (lab R q.owner (coreEval q v))
  | earlierRow (g : Fin a) (q : TailBand b M next W T) (v : Fin (T q.owner))
      (j : Fin v.val) (hv : v.val≤q.d) :
      P q.owner (tailSelected q v j)=g →
      UnitOrigin g (lab R q.owner (tailSelected q v j)) (lab R q.owner (tailEval q v))

/-- Membership on exactly the supplied common marks. No rank of a
candidate seat matrix or specialization is assumed in this lemma. -/
theorem unit_origin_of_chart
    (ho : ∀ i, StrictMono (fun l : Fin (M i) => (R ⟨i,l⟩).val))
    (y : ListOf r b) (z : ListOf r c)
    (H : ∀ i, Matrix (Fin b) (Fin (b-M i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab R i)) (H i))
    (hP : ∀ i (j : Fin (b-M (next i)) ↪ Fin (M i)),
      (((labels y (lab R i))*H (next i)).submatrix j id).det≠0)
    (g : Fin a) (m e : Fin r)
    (h : UnitOrigin (b:=b) (next:=next) (W:=W) (T:=T) R P g m e) :
    box (axis g) (y m) (z e) ∈ sameRaw R next (withSplitAddress R W T P) y z := by
  cases h with
  | ordinary p =>
    exact unit_ordinary_origin R P g _ y z
  | coreRow q v j hI =>
    exact unit_core_or_plain_origin R P ho g q v j y z
      (H (next q.owner)) (hH (next q.owner)) (hP q.owner (inPart (coreFrame R P ho q v))) hI
  | earlierRow q v j hv hI =>
    exact unit_earlier_origin R P g q v hv j y z
      (H (next q.owner)) (hH (next q.owner)) (hP q.owner (inPart (tailFrame R P q v hv))) hI

/-- The closure actually used by an ordinary rank block, preserving
the exact middle/third label pairing. -/
theorem unit_block_origin_of_chart {J : Type*}
    (ho : ∀ i, StrictMono (fun l : Fin (M i) => (R ⟨i,l⟩).val))
    (y : ListOf r b) (z : ListOf r c)
    (H : ∀ i, Matrix (Fin b) (Fin (b-M i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab R i)) (H i))
    (hP : ∀ i (j : Fin (b-M (next i)) ↪ Fin (M i)),
      (((labels y (lab R i))*H (next i)).submatrix j id).det≠0)
    (g : Fin a) (m e : J → Fin r)
    (h : ∀ j, UnitOrigin (b:=b) (next:=next) (W:=W) (T:=T) R P g (m j) (e j)) :
    ∀ j, box (axis g) (y (m j)) (z (e j)) ∈ sameRaw R next (withSplitAddress R W T P) y z :=
  fun j => unit_origin_of_chart R P ho y z H hH hP g (m j) (e j) (h j)

#print axioms unit_origin_of_chart
#print axioms unit_block_origin_of_chart
end
end RectangularH3.SmallWide.Paired186
