import CoreFanCert43W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate43W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 21) (i : Fin 17) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 21) (j : Fin 2) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 21) (i : Fin 17) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 21) (j : Fin 2) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 21) (i : Fin 17) : ZMod 1009 := xInt l i
def y (l : Fin 21) (j : Fin 2) : ZMod 1009 := yInt l j
def F : Matrix (Fin 17 × Fin 2) (Fin 13) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*2+ij.2.val) d.val
def J : Matrix (Fin 21) (Fin 5) (ZMod 1009) := jPack.matrix
def col : Fin 65 ≃ Fin 5 × Fin 13 := (@finProdFinEquiv 5 13).symm
def cols (i : Fin 2) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
def pick : Fin 65 → OrderedRows151 17 9 2 2 21 13 :=
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inr (0,0))), .inr (.inr (.inr (0,1))), .inr (.inr (.inr (0,2))), .inr (.inr (.inr (0,3))), .inr (.inr (.inr (0,4))), .inr (.inr (.inr (0,5))), .inr (.inr (.inr (0,6))), .inr (.inr (.inr (0,7))), .inr (.inr (.inr (0,8))), .inr (.inr (.inr (0,9))), .inr (.inr (.inr (0,10))), .inr (.inr (.inr (0,11))), .inr (.inr (.inl (1,0))), .inr (.inr (.inr (1,0))), .inr (.inr (.inr (1,1))), .inr (.inr (.inr (1,2))), .inr (.inr (.inr (1,3))), .inr (.inr (.inr (1,4))), .inr (.inr (.inr (1,5))), .inr (.inr (.inr (1,6))), .inr (.inr (.inr (1,7))), .inr (.inr (.inr (1,8))), .inr (.inr (.inr (1,9))), .inr (.inr (.inr (1,10))), .inr (.inr (.inr (1,11))), .inr (.inr (.inl (2,0))), .inr (.inr (.inr (2,0))), .inr (.inr (.inr (2,1))), .inr (.inr (.inr (2,2))), .inr (.inr (.inr (2,3))), .inr (.inr (.inr (2,4))), .inr (.inr (.inr (2,5))), .inr (.inr (.inr (2,6))), .inr (.inr (.inr (2,7))), .inr (.inr (.inr (2,8))), .inr (.inr (.inr (2,9))), .inr (.inr (.inr (2,10))), .inr (.inr (.inr (2,11))), .inr (.inr (.inl (3,0))), .inr (.inr (.inr (3,0))), .inr (.inr (.inr (3,1))), .inr (.inr (.inr (3,2))), .inr (.inr (.inr (3,3))), .inr (.inr (.inr (3,4))), .inr (.inr (.inr (3,5))), .inr (.inr (.inr (3,6))), .inr (.inr (.inr (3,7))), .inr (.inr (.inr (3,8))), .inr (.inr (.inr (3,9))), .inr (.inr (.inr (3,10))), .inr (.inr (.inr (3,11))), .inr (.inr (.inl (4,0))), .inr (.inr (.inr (4,0))), .inr (.inr (.inr (4,1))), .inr (.inr (.inr (4,2))), .inr (.inr (.inr (4,3))), .inr (.inr (.inr (4,4))), .inr (.inr (.inr (4,5))), .inr (.inr (.inr (4,6))), .inr (.inr (.inr (4,7))), .inr (.inr (.inr (4,8))), .inr (.inr (.inr (4,9))), .inr (.inr (.inr (4,10))), .inr (.inr (.inr (4,11)))]
def extra := orderedExtra157 true cols y F
def reduced : Matrix (OrderedRows151 17 9 2 2 21 13) (Fin 5 × Fin 13) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 21) (Fin 17 × Fin 2) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate43W200
