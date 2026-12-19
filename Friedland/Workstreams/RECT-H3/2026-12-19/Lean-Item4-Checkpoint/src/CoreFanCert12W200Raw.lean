import CoreFanCert12W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate12W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 8) (i : Fin 12) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 8) (j : Fin 1) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 15) (i : Fin 12) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 15) (j : Fin 2) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 8) (i : Fin 12) : ZMod 1009 := xInt l i
def y (l : Fin 8) (j : Fin 1) : ZMod 1009 := yInt l j
def F : Matrix (Fin 12 × Fin 2) (Fin 9) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*2+ij.2.val) d.val
def J : Matrix (Fin 8) (Fin 3) (ZMod 1009) := jPack.matrix
def col : Fin 27 ≃ Fin 3 × Fin 9 := (@finProdFinEquiv 3 9).symm
def cols (i : Fin 2) : Fin 1 := ⟨i.val%1,Nat.mod_lt _ (by decide)⟩
def pick : Fin 27 → OrderedRows151 12 7 1 2 8 9 :=
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inl (0,1))), .inr (.inr (.inl (1,0))), .inr (.inr (.inl (1,1))), .inr (.inr (.inl (2,0))), .inr (.inr (.inl (2,1))), .inr (.inr (.inl (3,0))), .inr (.inr (.inl (3,1))), .inr (.inr (.inl (4,0))), .inr (.inr (.inl (4,1))), .inr (.inr (.inl (5,0))), .inr (.inr (.inl (5,1))), .inr (.inr (.inl (6,0))), .inr (.inr (.inl (6,1))), .inr (.inl (⟨0,by decide⟩,0,0)), .inr (.inl (⟨0,by decide⟩,0,1)), .inr (.inl (⟨1,by decide⟩,0,0)), .inr (.inl (⟨1,by decide⟩,0,1)), .inr (.inr (.inl (7,0))), .inr (.inr (.inl (7,1))), .inr (.inl (⟨2,by decide⟩,0,0)), .inr (.inl (⟨2,by decide⟩,0,1)), .inr (.inl (⟨3,by decide⟩,0,0)), .inr (.inl (⟨3,by decide⟩,0,1)), .inr (.inl (⟨4,by decide⟩,0,0)), .inr (.inl (⟨4,by decide⟩,0,1)), .inr (.inl (⟨5,by decide⟩,0,0))]
def extra := orderedExtra157 false cols y F
def reduced : Matrix (OrderedRows151 12 7 1 2 8 9) (Fin 3 × Fin 9) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 15) (Fin 12 × Fin 2) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate12W200
