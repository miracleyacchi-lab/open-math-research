import CoreFanCert11W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate11W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 8) (i : Fin 12) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 8) (j : Fin 1) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 8) (i : Fin 12) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 8) (j : Fin 1) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 8) (i : Fin 12) : ZMod 1009 := xInt l i
def y (l : Fin 8) (j : Fin 1) : ZMod 1009 := yInt l j
def F : Matrix (Fin 12 × Fin 1) (Fin 4) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*1+ij.2.val) d.val
def J : Matrix (Fin 8) (Fin 3) (ZMod 1009) := jPack.matrix
def col : Fin 12 ≃ Fin 3 × Fin 4 := (@finProdFinEquiv 3 4).symm
def cols (i : Fin 1) : Fin 1 := ⟨i.val%1,Nat.mod_lt _ (by decide)⟩
def pick : Fin 12 → OrderedRows151 12 7 1 1 8 4 :=
  ![.inr (.inr (.inr (0,0))), .inr (.inr (.inr (0,1))), .inr (.inr (.inr (0,2))), .inr (.inr (.inr (0,3))), .inr (.inr (.inr (1,0))), .inr (.inr (.inr (1,1))), .inr (.inr (.inr (1,2))), .inr (.inr (.inr (1,3))), .inr (.inr (.inr (2,0))), .inr (.inr (.inr (2,1))), .inr (.inr (.inr (2,2))), .inr (.inr (.inr (2,3)))]
def extra := orderedExtra157 true cols y F
def reduced : Matrix (OrderedRows151 12 7 1 1 8 4) (Fin 3 × Fin 4) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 8) (Fin 12 × Fin 1) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate11W200
