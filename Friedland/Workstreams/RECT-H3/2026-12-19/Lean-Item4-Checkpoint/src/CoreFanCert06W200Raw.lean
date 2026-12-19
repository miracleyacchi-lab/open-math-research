import CoreFanCert06W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate06W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 11) (i : Fin 9) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 11) (j : Fin 2) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 5) (i : Fin 9) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 5) (j : Fin 1) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 11) (i : Fin 9) : ZMod 1009 := xInt l i
def y (l : Fin 11) (j : Fin 2) : ZMod 1009 := yInt l j
def F : Matrix (Fin 9 × Fin 1) (Fin 4) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*1+ij.2.val) d.val
def J : Matrix (Fin 11) (Fin 5) (ZMod 1009) := jPack.matrix
def col : Fin 20 ≃ Fin 5 × Fin 4 := (@finProdFinEquiv 5 4).symm
def cols (i : Fin 1) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
def pick : Fin 20 → OrderedRows151 9 6 2 1 11 4 :=
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inl (1,0))), .inr (.inr (.inl (2,0))), .inr (.inr (.inl (3,0))), .inr (.inr (.inl (4,0))), .inr (.inr (.inl (5,0))), .inr (.inr (.inl (6,0))), .inr (.inr (.inl (7,0))), .inr (.inr (.inl (8,0))), .inr (.inl (⟨0,by decide⟩,0,0)), .inr (.inl (⟨0,by decide⟩,1,0)), .inr (.inl (⟨1,by decide⟩,0,0)), .inr (.inr (.inl (9,0))), .inr (.inl (⟨1,by decide⟩,1,0)), .inr (.inl (⟨2,by decide⟩,0,0)), .inr (.inl (⟨2,by decide⟩,1,0)), .inr (.inr (.inl (10,0))), .inr (.inl (⟨3,by decide⟩,0,0)), .inr (.inl (⟨3,by decide⟩,1,0)), .inr (.inl (⟨4,by decide⟩,0,0))]
def extra := orderedExtra157 false cols y F
def reduced : Matrix (OrderedRows151 9 6 2 1 11 4) (Fin 5 × Fin 4) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 5) (Fin 9 × Fin 1) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate06W200
