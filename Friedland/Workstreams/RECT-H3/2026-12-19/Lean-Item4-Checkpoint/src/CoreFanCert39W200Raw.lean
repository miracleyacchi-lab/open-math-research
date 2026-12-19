import CoreFanCert39W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate39W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 32) (i : Fin 17) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 32) (j : Fin 3) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 32) (i : Fin 17) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 32) (j : Fin 3) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 32) (i : Fin 17) : ZMod 1009 := xInt l i
def y (l : Fin 32) (j : Fin 3) : ZMod 1009 := yInt l j
def F : Matrix (Fin 17 × Fin 3) (Fin 19) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*3+ij.2.val) d.val
def J : Matrix (Fin 32) (Fin 8) (ZMod 1009) := jPack.matrix
def col : Fin 152 ≃ Fin 8 × Fin 19 := (@finProdFinEquiv 8 19).symm
def cols (i : Fin 3) : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
def pick : Fin 152 → OrderedRows151 17 9 3 3 32 19 :=
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inl (0,1))), .inr (.inr (.inr (0,0))), .inr (.inr (.inr (0,1))), .inr (.inr (.inr (0,2))), .inr (.inr (.inr (0,3))), .inr (.inr (.inr (0,4))), .inr (.inr (.inr (0,5))), .inr (.inr (.inr (0,6))), .inr (.inr (.inr (0,7))), .inr (.inr (.inr (0,8))), .inr (.inr (.inr (0,9))), .inr (.inr (.inr (0,10))), .inr (.inr (.inr (0,11))), .inr (.inr (.inr (0,12))), .inr (.inr (.inr (0,13))), .inr (.inr (.inr (0,14))), .inr (.inr (.inr (0,15))), .inr (.inr (.inl (1,0))), .inr (.inr (.inl (1,1))), .inr (.inr (.inr (1,0))), .inr (.inr (.inr (1,1))), .inr (.inr (.inr (1,2))), .inr (.inr (.inr (1,3))), .inr (.inr (.inr (1,4))), .inr (.inr (.inr (1,5))), .inr (.inr (.inr (1,6))), .inr (.inr (.inr (1,7))), .inr (.inr (.inr (1,8))), .inr (.inr (.inr (1,9))), .inr (.inr (.inr (1,10))), .inr (.inr (.inr (1,11))), .inr (.inr (.inr (1,12))), .inr (.inr (.inr (1,13))), .inr (.inr (.inr (1,14))), .inr (.inr (.inr (1,15))), .inr (.inr (.inl (2,0))), .inr (.inr (.inl (2,1))), .inr (.inr (.inr (2,0))), .inr (.inr (.inr (2,1))), .inr (.inr (.inr (2,2))), .inr (.inr (.inr (2,3))), .inr (.inr (.inr (2,4))), .inr (.inr (.inr (2,5))), .inr (.inr (.inr (2,6))), .inr (.inr (.inr (2,7))), .inr (.inr (.inr (2,8))), .inr (.inr (.inr (2,9))), .inr (.inr (.inr (2,10))), .inr (.inr (.inr (2,11))), .inr (.inr (.inr (2,12))), .inr (.inr (.inr (2,13))), .inr (.inr (.inr (2,14))), .inr (.inr (.inr (2,15))), .inr (.inr (.inl (3,0))), .inr (.inr (.inl (3,1))), .inr (.inr (.inr (3,0))), .inr (.inr (.inr (3,1))), .inr (.inr (.inr (3,2))), .inr (.inr (.inr (3,3))), .inr (.inr (.inr (3,4))), .inr (.inr (.inr (3,5))), .inr (.inr (.inr (3,6))), .inr (.inr (.inr (3,7))), .inr (.inr (.inr (3,8))), .inr (.inr (.inr (3,9))), .inr (.inr (.inr (3,10))), .inr (.inr (.inr (3,11))), .inr (.inr (.inr (3,12))), .inr (.inr (.inr (3,13))), .inr (.inr (.inr (3,14))), .inr (.inr (.inr (3,15))), .inr (.inr (.inl (4,0))), .inr (.inr (.inl (4,1))), .inr (.inr (.inr (4,0))), .inr (.inr (.inr (4,1))), .inr (.inr (.inr (4,2))), .inr (.inr (.inr (4,3))), .inr (.inr (.inr (4,4))), .inr (.inr (.inr (4,5))), .inr (.inr (.inr (4,6))), .inr (.inr (.inr (4,7))), .inr (.inr (.inr (4,8))), .inr (.inr (.inr (4,9))), .inr (.inr (.inr (4,10))), .inr (.inr (.inr (4,11))), .inr (.inr (.inr (4,12))), .inr (.inr (.inr (4,13))), .inr (.inr (.inr (4,14))), .inr (.inr (.inr (4,15))), .inr (.inr (.inl (5,0))), .inr (.inr (.inl (5,1))), .inr (.inr (.inr (5,0))), .inr (.inr (.inr (5,1))), .inr (.inr (.inr (5,2))), .inr (.inr (.inr (5,3))), .inr (.inr (.inr (5,4))), .inr (.inr (.inr (5,5))), .inr (.inr (.inr (5,6))), .inr (.inr (.inr (5,7))), .inr (.inr (.inr (5,8))), .inr (.inr (.inr (5,9))), .inr (.inr (.inr (5,10))), .inr (.inr (.inr (5,11))), .inr (.inr (.inr (5,12))), .inr (.inr (.inr (5,13))), .inr (.inr (.inr (5,14))), .inr (.inr (.inr (5,15))), .inr (.inr (.inl (6,0))), .inr (.inr (.inl (6,1))), .inr (.inr (.inr (6,0))), .inr (.inr (.inr (6,1))), .inr (.inr (.inr (6,2))), .inr (.inr (.inr (6,3))), .inr (.inr (.inr (6,4))), .inr (.inr (.inr (6,5))), .inr (.inr (.inr (6,6))), .inr (.inr (.inr (6,7))), .inr (.inr (.inr (6,8))), .inr (.inr (.inr (6,9))), .inr (.inr (.inr (6,10))), .inr (.inr (.inr (6,11))), .inr (.inr (.inr (6,12))), .inr (.inr (.inr (6,13))), .inr (.inr (.inr (6,14))), .inr (.inr (.inr (6,15))), .inr (.inr (.inl (7,0))), .inr (.inr (.inl (7,1))), .inr (.inr (.inr (7,0))), .inr (.inr (.inr (7,1))), .inr (.inr (.inr (7,2))), .inr (.inr (.inr (7,3))), .inr (.inr (.inr (7,4))), .inr (.inr (.inr (7,5))), .inr (.inr (.inr (7,6))), .inr (.inr (.inr (7,7))), .inr (.inr (.inr (7,8))), .inr (.inr (.inr (7,9))), .inr (.inr (.inr (7,10))), .inr (.inr (.inr (7,11))), .inr (.inr (.inr (7,12))), .inr (.inr (.inr (7,13))), .inr (.inr (.inr (7,14))), .inr (.inr (.inr (7,15))), .inr (.inr (.inl (8,0))), .inr (.inr (.inl (8,1))), .inr (.inr (.inr (8,0))), .inr (.inr (.inr (8,1))), .inr (.inr (.inr (8,2))), .inr (.inr (.inr (8,3))), .inr (.inr (.inr (8,4))), .inr (.inr (.inr (8,5)))]
def extra := orderedExtra157 true cols y F
def reduced : Matrix (OrderedRows151 17 9 3 3 32 19) (Fin 8 × Fin 19) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 32) (Fin 17 × Fin 3) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate39W200
