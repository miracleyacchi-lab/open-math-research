import CoreFanSeedFrame228

/-! Frame transport for the literal different-size ordered tests. Only
the projected source factors and target quotient frame are read by
this single ordered matrix. The remaining data of the Bool pair are
unused here and will be installed by the simultaneous roster theorem. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
variable {p k n m R T G : ℕ}

def fanCrossDims240 (L R : ℕ) : Bool → ℕ
  | false => L
  | true => R

def fanCrossBlock240 (x : Fin R → Fin p → ℂ) (y : Fin R → Fin n → ℂ)
    (F : Matrix (Fin p × Fin m) (Fin G) ℂ) :
    Blocks149 (fanCrossDims240 n m) (fanCrossDims240 0 G) (fanCrossDims240 R T) p where
  x
   | ⟨false,l⟩ => x l
   | ⟨true,_⟩ => 0
  y
   | false => y
   | true => 0
  F
   | false => 0
   | true => fun i j d => F (i,j) d

theorem fan_cross_seed_rank240
    (x : Fin R → Fin p → ℂ) (y : Fin R → Fin n → ℂ)
    (F W : Matrix (Fin p × Fin m) (Fin G) ℂ)
    (hr : W.mulVecLin.range ≤ F.mulVecLin.range)
    (hW : Function.Injective W.mulVec)
    (hF : Function.Injective (coreOrderedMatrix151 (k := k) x y (fun i j d => F (i,j) d) 0).mulVec) :
    Function.Injective (coreOrderedMatrix151 (k := k) x y (fun i j d => W (i,j) d) 0).mulVec := by
  let A := fanCrossBlock240 (T:=0) x y F
  let B := fanCrossBlock240 (T:=0) x y W
  have hP : Function.Injective (actualCoreOrderedMatrix151 (k:=k) A false true).mulVec := hF
  exact ordered_rank_context_frame224 A B false true rfl rfl hr hW hP

#print axioms fan_cross_seed_rank240
end RectangularH3.FortyEight.SmallWide
