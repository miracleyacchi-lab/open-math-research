import FAV24OwnerRawPlanV142039

open scoped BigOperators
namespace RectangularH3.FA2039S

/-- Scalar-only V24 packet table data. These are intended to be decoded
from compact arithmetic plan records. The proof fields are separated;
no rank computation is encoded by this record. -/
structure RawOwnerData2039 (a b r : ℕ) where
  M : Fin a→ℕ
  d : Fin a→ℕ
  ng : Fin a→ℕ
  k : ∀i,Fin (ng i)→ℕ
  q : ∀i,Fin (ng i)→ℕ
  sendA : ∀i,Fin (ng i)→Fin a
  sendB : ∀i,Fin (ng i)→Fin a
  bits : ∀i,Fin (ng i)→ℕ

namespace RawOwnerData2039
variable {a b r : ℕ} (D : RawOwnerData2039 a b r)

def ownerOK : Prop :=
  3≤a ∧
  (∑i,D.M i=r) ∧
  (∀i,∑j,(D.k i j+D.q i j)=D.M i) ∧
  (∀i j,D.d i+1≤D.k i j) ∧
  (∀i j,D.q i j≤D.d i) ∧
  (∀i,b-D.M (nextOwner2039 i)+D.d i=D.M i) ∧
  (∀i,D.M i≤b) ∧
  (∀i j,D.sendA i j≠i ∧ D.sendA i j≠nextOwner2039 i) ∧
  (∀i j,D.sendB i j≠i ∧ D.sendB i j≠nextOwner2039 i)

instance ownerDecidable : Decidable D.ownerOK := by unfold ownerOK;infer_instance

def toPlan (ok : D.ownerOK) : RawOwnerPlan2039 a b r where
  aBound:=ok.1
  M:=D.M
  d:=D.d
  ng:=D.ng
  k:=D.k
  q:=D.q
  totalOwner:=ok.2.1
  totalPacket:=ok.2.2.1
  fit:=ok.2.2.2.1
  tailFit:=ok.2.2.2.2.1
  sizeEq:=ok.2.2.2.2.2.1
  ownerBound:=ok.2.2.2.2.2.2.1
  sendA:=D.sendA
  sendB:=D.sendB
  awayA:=ok.2.2.2.2.2.2.2.1
  awayB:=ok.2.2.2.2.2.2.2.2
  bits:=D.bits

/-- A finite proof certificate consists only of the integer owner
constraints and the literal V24 paid receiver counts. The conclusion
is the original unconditional GridSpan, via a single uniform physical
proof (all new stages still require strict/K validation). -/
theorem grid_of_raw_data (c : ℕ) (maxArm : Fin a→ℕ)
    (owner : D.ownerOK) (seats : (D.toPlan owner).numericOK c maxArm) :
    GridSpan a b c r :=
  (D.toPlan owner).grid_of_numeric_plan c maxArm seats

end RawOwnerData2039
#print axioms RawOwnerData2039.grid_of_raw_data
end RectangularH3.FA2039S
