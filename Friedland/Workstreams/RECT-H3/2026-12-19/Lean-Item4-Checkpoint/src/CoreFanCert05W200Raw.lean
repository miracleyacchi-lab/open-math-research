import CoreFanCert05W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate05W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 11) (i : Fin 9) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 11) (j : Fin 2) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 11) (i : Fin 9) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 11) (j : Fin 2) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 11) (i : Fin 9) : ZMod 1009 := xInt l i
def y (l : Fin 11) (j : Fin 2) : ZMod 1009 := yInt l j
def F : Matrix (Fin 9 × Fin 2) (Fin 7) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*2+ij.2.val) d.val
def J : Matrix (Fin 11) (Fin 5) (ZMod 1009) := jPack.matrix
def col : Fin 35 ≃ Fin 5 × Fin 7 := (@finProdFinEquiv 5 7).symm
def cols (i : Fin 2) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
def pick : Fin 35 → OrderedRows151 9 6 2 2 11 7 :=
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inr (0,0))), .inr (.inr (.inr (0,1))), .inr (.inr (.inr (0,2))), .inr (.inr (.inr (0,3))), .inr (.inr (.inr (0,4))), .inr (.inr (.inr (0,5))), .inr (.inr (.inl (1,0))), .inr (.inr (.inr (1,0))), .inr (.inr (.inr (1,1))), .inr (.inr (.inr (1,2))), .inr (.inr (.inr (1,3))), .inr (.inr (.inr (1,4))), .inr (.inr (.inr (1,5))), .inr (.inr (.inl (2,0))), .inr (.inr (.inr (2,0))), .inr (.inr (.inr (2,1))), .inr (.inr (.inr (2,2))), .inr (.inr (.inr (2,3))), .inr (.inr (.inr (2,4))), .inr (.inr (.inr (2,5))), .inr (.inr (.inl (3,0))), .inr (.inr (.inr (3,0))), .inr (.inr (.inr (3,1))), .inr (.inr (.inr (3,2))), .inr (.inr (.inr (3,3))), .inr (.inr (.inr (3,4))), .inr (.inr (.inr (3,5))), .inr (.inr (.inl (4,0))), .inr (.inr (.inr (4,0))), .inr (.inr (.inr (4,1))), .inr (.inr (.inr (4,2))), .inr (.inr (.inr (4,3))), .inr (.inr (.inr (4,4))), .inr (.inr (.inr (4,5)))]
def extra := orderedExtra157 true cols y F
def reduced : Matrix (OrderedRows151 9 6 2 2 11 7) (Fin 5 × Fin 7) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 11) (Fin 9 × Fin 2) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate05W200
