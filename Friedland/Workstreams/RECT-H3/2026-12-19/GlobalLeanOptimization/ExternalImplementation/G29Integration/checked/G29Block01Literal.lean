import Mathlib.Tactic.NormNum.Prime
import G29Block01PhysicalRows
import G29Block01Raw
import ModularLift

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 7000

def rawX01 : ListOf 608 25 := fun i k => rawX01Int i k
def rawY01 : ListOf 608 47 := fun i k => rawY01Int i k

def pointRowX (j : Fin 2208) : Fin 608 :=
  ⟨(selectedPoint01 j).1,(selectedPoint01_bounds j).1⟩
def pointRowY (j : Fin 2208) : Fin 608 :=
  ⟨(selectedPoint01 j).2.1,(selectedPoint01_bounds j).2⟩

def intFirst01 : J01 → Fin 25 → Int
  | .inl (.inl (k,_)) => rawX01Int (ownerLift01 k)
  | .inl (.inr (_,u)) => fun v => if u.succ=v then 1 else 0
  | .inr j => rawX01Int (pointRowX j)

def intSecond01 : J01 → Fin 47 → Int
  | .inl (.inl (_,u)) => fun v => if u=v then 1 else 0
  | .inl (.inr (k,_)) => rawY01Int (ownerLift01 k)
  | .inr j => rawY01Int (pointRowY j)

def intThird01 : J01 → Fin 75 → Int
  | .inl (.inl (k,_)) => fun v => if owner (ownerLift01 k)=v then 1 else 0
  | .inl (.inr (k,_)) => fun v => if owner (ownerLift01 k)=v then 1 else 0
  | .inr j => fun v => if v.val ∈ (selectedPoint01 j).2.2 then 1 else 0

abbrev Physical01 := WideBlockIndex classify (0 : Fin 38) 25 47

def intLiteral01 : Matrix Physical01 J01 Int :=
  Matrix.of fun p j => intFirst01 j p.1 * (intSecond01 j p.2.1 * intThird01 j p.2.2.val)

def modLiteral01 : Matrix Physical01 J01 (ZMod 1009) :=
  intLiteral01.map (Int.castRingHom (ZMod 1009))

theorem intFirst01_cast (j : J01) (u : Fin 25) :
    (intFirst01 j u : ℂ) = valAt rawX01 (rows01 j).1.1 u := by
  rcases j with (⟨k,v⟩|⟨k,v⟩)|j
  · rfl
  · by_cases h : v.succ=u <;> simp [intFirst01,rows01,armRow01,valAt,axis,h]
  · rfl

theorem intSecond01_cast (j : J01) (v : Fin 47) :
    (intSecond01 j v : ℂ) = valAt rawY01 (rows01 j).1.2 v := by
  rcases j with (⟨k,u⟩|⟨k,u⟩)|j
  · by_cases h : u=v <;> simp [intSecond01,rows01,armRow01,valAt,axis,h]
  · rfl
  · rfl

theorem intThird01_cast (j : J01) (k : Fin 75) :
    (intThird01 j k : ℂ) = (rows01 j).2 k := by
  rcases j with (⟨z,v⟩|⟨z,u⟩)|j
  · by_cases h : owner (ownerLift01 z)=k <;>
      simp [intThird01,rows01,armRow01,axis,h]
  · by_cases h : owner (ownerLift01 z)=k <;>
      simp [intThird01,rows01,armRow01,axis,h]
  · by_cases h : k.val ∈ (selectedPoint01 j).2.2 <;>
      simp [intThird01,rows01,pointRow01,third01,h]

theorem intLiteral01_cast :
    intLiteral01.map (Int.castRingHom ℂ) =
      wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01 := by
  ext p j
  change ((intFirst01 j p.1 * (intSecond01 j p.2.1 * intThird01 j p.2.2.val) : Int) : ℂ) = _
  rw [Int.cast_mul,Int.cast_mul,intFirst01_cast,intSecond01_cast,intThird01_cast]
  rfl

theorem block01_surjective_of_literal_mod
    (h : Function.Surjective modLiteral01.mulVec) :
    Function.Surjective (wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01).mulVec := by
  let _ : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  rw [← intLiteral01_cast]
  exact RectangularH3.int_matrix_surjective_of_mod (p := 1009) (F := ℂ) intLiteral01 h

#print axioms intLiteral01_cast
#print axioms block01_surjective_of_literal_mod
end
end RectangularH3.External.G29
