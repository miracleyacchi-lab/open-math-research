import FAR5PackedRectangularProductsV42039

open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5

/-- Pure, executable integer data for one actual rectangular product.
The dimensions are literal. Oversized/malformed arrays cannot create a
false proof: every matrix is decoded with the same literal finite index,
all actual identifications are separately proved, and validity checks
every packing/equality used by the generic modular-product theorem. -/
structure PackedRectLiteral2039 where
  left : Array Nat
  right : Array Nat
  rem : Array Nat
  quotient : Array Nat
  wideRight : Array Nat
  wideRem : Array Nat
  wideQuotient : Array Nat
  base : Nat
  quotientBase : Nat

namespace PackedRectLiteral2039
variable (D:PackedRectLiteral2039) (m n k p:Nat)

def shape : Prop :=
  D.left.size=m ∧ D.right.size=k ∧ D.rem.size=m ∧ D.quotient.size=m ∧
  D.wideRight.size=k ∧ D.wideRem.size=m ∧ D.wideQuotient.size=m

def L : Matrix (Fin m) (Fin k) (ZMod p) :=
  natRectMatrix p (fun i j=>radixDigit p D.left[i.val]! j)
def R : Matrix (Fin k) (Fin n) (ZMod p) :=
  natRectMatrix p (fun i j=>radixDigit p D.right[i.val]! j)
def result : Matrix (Fin m) (Fin n) (ZMod p) :=
  natRectMatrix p (fun i j=>radixDigit p D.rem[i.val]! j)

/-- Literal checked finite equalities. Only one large integer dot
product per output row; there is no field matrix rank computation or
separate per-entry modular product in this gate. -/
def valid : Prop :=
  D.shape m k ∧ 0<p ∧ 0<D.base ∧ 0<D.quotientBase ∧
  k*(p-1)*(p-1)<D.base ∧ p*(D.quotientBase-1)+(p-1)<D.base ∧
  (∀i:Fin k,D.wideRight[i.val]! = spreadDigits p D.base n D.right[i.val]!) ∧
  (∀i:Fin m,D.wideRem[i.val]! = spreadDigits p D.base n D.rem[i.val]!) ∧
  (∀i:Fin m,D.wideQuotient[i.val]! = spreadDigits D.quotientBase D.base n D.quotient[i.val]!) ∧
  (∀i:Fin m,packedRowDot p k D.left[i.val]! (fun j:Fin k=>D.wideRight[j.val]!)=
    p*D.wideQuotient[i.val]!+D.wideRem[i.val]!)

instance : Decidable (D.shape m k) := by unfold shape;infer_instance
instance : Decidable (D.valid m n k p) := by unfold valid;infer_instance

/-- Exact modular matrix equality from the integer certificate. -/
theorem sound (h:D.valid m n k p) :
    D.L m k p*D.R n k p=D.result m n p := by
  obtain ⟨_,hp,hB,hQ,cap,qcap,hc,hr,hq,test⟩:=h
  exact compact_rect_product2039 D.base D.quotientBase
    (fun i=>D.left[i.val]!) (fun i=>D.right[i.val]!) (fun i=>D.rem[i.val]!)
    (fun i=>D.quotient[i.val]!) (fun i=>D.wideRight[i.val]!)
    (fun i=>D.wideRem[i.val]!) (fun i=>D.wideQuotient[i.val]!)
    hp hB hQ cap qcap hc hr hq test

/-- Consume only exact identifications of the decoded factors with
physical radial/arm/stage matrices, not a supplied rank. -/
theorem read_sound (h:D.valid m n k p)
    (A:Matrix (Fin m) (Fin k) (ZMod p)) (C:Matrix (Fin k) (Fin n) (ZMod p))
    (O:Matrix (Fin m) (Fin n) (ZMod p))
    (hA:A=D.L m k p) (hC:C=D.R n k p) (hO:O=D.result m n p) : A*C=O := by
  rw [hA,hC,hO]
  exact D.sound m n k p h

#print axioms sound
#print axioms read_sound
end PackedRectLiteral2039
end FACombo.R5
