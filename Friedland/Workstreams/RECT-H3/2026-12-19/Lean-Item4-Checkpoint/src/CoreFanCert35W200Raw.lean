import CoreFanCert35W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate35W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 11) (i : Fin 17) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 11) (j : Fin 1) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 11) (i : Fin 17) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 11) (j : Fin 1) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 11) (i : Fin 17) : ZMod 1009 := xInt l i
def y (l : Fin 11) (j : Fin 1) : ZMod 1009 := yInt l j
def F : Matrix (Fin 17 × Fin 1) (Fin 6) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*1+ij.2.val) d.val
def J : Matrix (Fin 11) (Fin 3) (ZMod 1009) := jPack.matrix
def col : Fin 18 ≃ Fin 3 × Fin 6 := (@finProdFinEquiv 3 6).symm
def cols (i : Fin 1) : Fin 1 := ⟨i.val%1,Nat.mod_lt _ (by decide)⟩
def pick : Fin 18 → OrderedRows151 17 9 1 1 11 6 :=
  ![.inr (.inr (.inr (0,0))), .inr (.inr (.inr (0,1))), .inr (.inr (.inr (0,2))), .inr (.inr (.inr (0,3))), .inr (.inr (.inr (0,4))), .inr (.inr (.inr (0,5))), .inr (.inr (.inr (1,0))), .inr (.inr (.inr (1,1))), .inr (.inr (.inr (1,2))), .inr (.inr (.inr (1,3))), .inr (.inr (.inr (1,4))), .inr (.inr (.inr (1,5))), .inr (.inr (.inr (2,0))), .inr (.inr (.inr (2,1))), .inr (.inr (.inr (2,2))), .inr (.inr (.inr (2,3))), .inr (.inr (.inr (2,4))), .inr (.inr (.inr (2,5)))]
def extra := orderedExtra157 true cols y F
def reduced : Matrix (OrderedRows151 17 9 1 1 11 6) (Fin 3 × Fin 6) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 11) (Fin 17 × Fin 1) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate35W200
