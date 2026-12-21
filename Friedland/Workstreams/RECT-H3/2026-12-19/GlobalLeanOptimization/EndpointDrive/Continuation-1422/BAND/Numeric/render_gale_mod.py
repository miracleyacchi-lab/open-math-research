from pathlib import Path
import numpy as np,sys
R=Path(sys.argv[1]); O=Path(sys.argv[2]); data=np.load(R/'h3-publish-1422/BAND/Numeric/pilot-gale.npz')
arr=lambda v:'#['+','.join(map(arr,v))+']' if isinstance(v,list) else str(v)
out='''import BandPilotGaleGlue1422
import D8GaleFiniteInjective1353
import BandRawCoordinates
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.BandPilotGale
open Gale Matrix
set_option maxRecDepth 8500
set_option maxHeartbeats 3000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Original row roster; the Gale relation is new, not the window Z. -/
def repSlot : Big ↪ Fin 135 where
  toFun := Sum.elim (fun i => ⟨95+i.val,by omega⟩) (fun i => ⟨i.val,by omega⟩)
  inj' := by
    intro u v h
    have hh := congrArg (@Fin.val 135) h
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        change 95+i.val = 95+j.val at hh
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j =>
        change 95+i.val = j.val at hh
        omega
    | inr i =>
      cases v with
      | inl j =>
        change i.val = 95+j.val at hh
        omega
      | inr j =>
        change i.val = j.val at hh
        exact congrArg Sum.inr (Fin.ext hh)

def xInt (t : Fin 135) (i : Fin 13) : Int :=
  if i.val=0 then 1 else ((LowDeficit.BAND.pilot1395.draw (t.val*24+i.val-1) % 1009 : Nat) : Int)
def yInt (t : Fin 135) (i : Fin 13) : Int :=
  if i.val=0 then 1 else ((LowDeficit.BAND.pilot1395.draw (t.val*24+12+i.val-1) % 1009 : Nat) : Int)

theorem xInt_mod_pilot (t : Fin 135) (i : Fin 13) :
    (xInt t i : ZMod 1009) = LowDeficit.BAND.pilot1395.coordX t i := by
  unfold xInt LowDeficit.BAND.EndpointInput.coordX
  split
  · simp only [Int.cast_one]
  · simp only [Int.cast_natCast]
    rfl

theorem yInt_mod_pilot (t : Fin 135) (i : Fin 13) :
    (yInt t i : ZMod 1009) = LowDeficit.BAND.pilot1395.coordY t i := by
  unfold yInt LowDeficit.BAND.EndpointInput.coordY
  split
  · simp only [Int.cast_one]
  · simp only [Int.cast_natCast]
    rfl

private def ltab : Array (Array Nat) := @COEFF@
def lInt (r : Fin 5) : Big → Int :=
  Sum.elim (fun j => if j=r then 1 else 0) (fun j => (((ltab[r.val]!)[j.val]! : Nat) : Int))

private theorem cast_l : (fun r j => (lInt r j : ℂ)) = coeff12 := by
  funext r j
  cases j with
  | inl i => by_cases h : i=r <;> simp [lInt,coeff12,h]
  | inr i =>
    change ((((ltab[r.val]!)[i.val]! : Nat) : Int) : ℂ) = _
    rw [Int.cast_natCast]; rfl

/-- The only remaining premise is modular injectivity of the complete,
uncompressed integer Gale operator for the fixed 17 labels. -/
theorem grid_13_13_95_of_pilot_mod_test1422
    (hI : Function.Injective
      ((integralGaleTest repSlot lInt xInt yInt).map (Int.castRingHom (ZMod 1009))).mulVec) :
    GridSpan 13 13 95 135 := by
  have h := actual_gale_of_mod_injective1353 (p:=1009) repSlot lInt xInt yInt hI
  rw [cast_l] at h
  exact grid_13_13_95_of_one_gale_witness1422 ⟨repSlot,_,_,h⟩

#print axioms xInt_mod_pilot
#print axioms yInt_mod_pilot
#print axioms grid_13_13_95_of_pilot_mod_test1422
end RectangularH3.BandPilotGale
'''.replace('@COEFF@',arr(data['L'][:,5:].tolist()))
(O/'BandPilotGaleMod1422.lean').write_text(out)
