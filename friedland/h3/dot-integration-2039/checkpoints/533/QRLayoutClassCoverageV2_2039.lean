import QRLiteralLayoutDispatchV3_2039
import Mathlib.Data.Fin.VecNotation

/- Repeated physical layout classes: one original local offer for
   each shape and same/distinct flag, not one per physical instance.
   Distinct equal-shape blocks require two actual labels; classes of
   multiplicity one do not demand an artificial second copy. No rank
   data or conjectural residuals are used here. -/
namespace RectangularH3.FAOriginalQR2039
noncomputable section
variable {a b r k u:ℕ} (L:QRLayout2039 a b r k u)
variable {T:Type*} [DecidableEq T]

theorem qrLayoutCoverByClasses2039
    (classOf:QRBlock k u→T) (shape:T→QRBlockShape2039) (count:T→ℕ)
    (shapeRead:∀ i,qrBlockShape2039 L i=shape (classOf i))
    (present:∀ i,0<count (classOf i))
    (two:∀ i j,i≠j→classOf i=classOf j→2≤count (classOf i))
    (bank:List QRRawPairKey2039)
    (same:∀t,0<count t→(⟨a,k,shape t,shape t,true⟩:QRRawPairKey2039)∈bank)
    (distinct:∀s t,0<count s→0<count t→(s≠t∨2≤count s)→
      (⟨a,k,shape s,shape t,false⟩:QRRawPairKey2039)∈bank):
    ∀ i j,qrLayoutPairKey2039 L i j∈bank := by
  intro i j
  by_cases h:i=j
  · subst j
    simpa [qrLayoutPairKey2039,shapeRead] using same (classOf i) (present i)
  · have ha:classOf i≠classOf j∨2≤count (classOf i):=by
      by_cases e:classOf i=classOf j
      · exact Or.inr (two i j h e)
      · exact Or.inl e
    simpa [qrLayoutPairKey2039,shapeRead,h] using
      distinct (classOf i) (classOf j) (present i) (present j) ha

/-- Exact three-class path of the 594 regular layouts: all k marked
    blocks share their original marked type, with two ordinary types
    repeated x and y times. The actual class map uses the actual
    physical label Sum branch, not just equality of type sizes. -/
def qrTableClass2039 (x:ℕ):QRBlock k u→Fin 3
  | .inl _=>0
  | .inr i=>if i.val<x then 1 else 2

def qrTableCount2039 (k x y:ℕ):Fin 3→ℕ:=![k,x,y]

theorem qrTableClassPresent2039 (x y:ℕ) (hu:u=x+y) (i:QRBlock k u):
    0<qrTableCount2039 k x y (qrTableClass2039 x i) := by
  rcases i with i|i
  · have h:=i.isLt
    simp [qrTableClass2039,qrTableCount2039]
    omega
  · by_cases h:i.val<x
    · simp [qrTableClass2039,qrTableCount2039,h]
      omega
    · have hi:=i.isLt
      simp [qrTableClass2039,qrTableCount2039,h]
      omega

theorem qrTableClassTwo2039 (x y:ℕ) (hu:u=x+y) (i j:QRBlock k u)
    (ne:i≠j) (same:qrTableClass2039 x i=qrTableClass2039 x j):
    2≤qrTableCount2039 k x y (qrTableClass2039 x i) := by
  rcases i with i|i <;> rcases j with j|j
  · have h1:=i.isLt
    have h2:=j.isLt
    have hn:i.val≠j.val:=fun h=>ne (congrArg Sum.inl (Fin.ext h))
    simp [qrTableClass2039,qrTableCount2039]
    omega
  · by_cases h:j.val<x <;> simp [qrTableClass2039,h] at same
  · by_cases h:i.val<x <;> simp [qrTableClass2039,h] at same
  · have h1:=i.isLt
    have h2:=j.isLt
    have hn:i.val≠j.val:=fun h=>ne (congrArg Sum.inr (Fin.ext h))
    by_cases ha:i.val<x <;> by_cases hb:j.val<x
    · simp [qrTableClass2039,qrTableCount2039,ha];omega
    · simp [qrTableClass2039,ha,hb] at same
    · simp [qrTableClass2039,ha,hb] at same
    · simp [qrTableClass2039,qrTableCount2039,ha];omega

#print axioms qrLayoutCoverByClasses2039
#print axioms qrTableClassPresent2039
#print axioms qrTableClassTwo2039
end
end RectangularH3.FAOriginalQR2039
