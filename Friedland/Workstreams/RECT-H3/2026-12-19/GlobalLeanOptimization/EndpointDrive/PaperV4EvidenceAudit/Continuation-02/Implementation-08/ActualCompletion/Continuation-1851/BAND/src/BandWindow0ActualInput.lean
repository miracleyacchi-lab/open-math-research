import BandWindow0ExactGlue
import BandPairPilotKernelTables

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Actual archive ordering: twelve first-arm coordinates followed by
twelve second-arm coordinates, in both arms omitting exactly index 0. -/
def win0ArmIndex (i : Fin 24) :
    {j : Fin 13 // j.val ≠ 0} ⊕ {j : Fin 13 // j.val ≠ 0} :=
  if h : i.val<12 then
    .inl ⟨⟨i.val+1,by omega⟩,by simp⟩
  else
    .inr ⟨⟨i.val-11,by have := i.isLt; omega⟩,by
      change i.val-11 ≠ 0
      omega⟩

/-- The three stored slice kernels are the only fresh coordinates in
the first window; there is no carry space. The coefficients come from
the same actual mark 95, not independent test marks. -/
def win0WeightBlock (K : Fin 3 → Matrix (Fin 34) (Fin 10) (ZMod 1009)) :
    Matrix (Fin 34) (Fin 30) (ZMod 1009) :=
  fun i j =>
    (pilot1395.bandWeight 0 (j.val/10) : ZMod 1009) *
      K ⟨j.val/10,by have := j.isLt; omega⟩ i ⟨j.val%10,Nat.mod_lt _ (by decide)⟩

def win0Physical (K : Fin 3 → Matrix (Fin 34) (Fin 10) (ZMod 1009)) :
    Matrix (Fin 24) (Fin 30) (ZMod 1009) :=
  let t : Fin 135 := 95
  let X : Fin 13 → ZMod 1009 := pilot1395.coordX t
  let Y : Fin 13 → ZMod 1009 := pilot1395.coordY t
  let A := retainedArmRows X Y * pairPilotN
  (A * win0WeightBlock K).submatrix win0ArmIndex id

/-- Exact input boundary of first-window numerical receipts.
The actual three slice kernels and the equality of the untouched
matrix are named, rather than assuming a numerical rank transfer. -/
theorem win0_physical_exact_of_receipts
    (K : Fin 3 → Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (hActual : win0Physical K=win0A)
    (hN : win0A*win0N=0)
    (hL : (win0L*win0A).submatrix id (fun p => win0Split (.inl p))=1)
    (v : Fin 30 → ZMod 1009) (hv : (win0Physical K).mulVec v=0) :
    win0N.mulVec (fun f => v (win0Split (.inr f)))=v :=
  win0_exact_of_receipts hN hL (win0Physical K) hActual v hv

#print axioms win0_physical_exact_of_receipts
end RectangularH3.LowDeficit.BAND
