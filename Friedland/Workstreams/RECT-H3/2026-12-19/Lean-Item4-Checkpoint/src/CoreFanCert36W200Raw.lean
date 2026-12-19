import CoreFanCert36W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate36W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 11) (i : Fin 17) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 11) (j : Fin 1) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 32) (i : Fin 17) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 32) (j : Fin 3) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 11) (i : Fin 17) : ZMod 1009 := xInt l i
def y (l : Fin 11) (j : Fin 1) : ZMod 1009 := yInt l j
def F : Matrix (Fin 17 × Fin 3) (Fin 19) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*3+ij.2.val) d.val
def J : Matrix (Fin 11) (Fin 3) (ZMod 1009) := jPack.matrix
def col : Fin 57 ≃ Fin 3 × Fin 19 := (@finProdFinEquiv 3 19).symm
def cols (i : Fin 3) : Fin 1 := ⟨i.val%1,Nat.mod_lt _ (by decide)⟩
def pick : Fin 57 → OrderedRows151 17 9 1 3 11 19 :=
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inl (0,1))), .inr (.inr (.inl (0,2))), .inr (.inr (.inl (1,0))), .inr (.inr (.inl (1,1))), .inr (.inr (.inl (1,2))), .inr (.inr (.inl (2,0))), .inr (.inr (.inl (2,1))), .inr (.inr (.inl (2,2))), .inr (.inr (.inl (3,0))), .inr (.inr (.inl (3,1))), .inr (.inr (.inl (3,2))), .inr (.inr (.inl (4,0))), .inr (.inr (.inl (4,1))), .inr (.inr (.inl (4,2))), .inr (.inr (.inl (5,0))), .inr (.inr (.inl (5,1))), .inr (.inr (.inl (5,2))), .inr (.inr (.inl (6,0))), .inr (.inr (.inl (6,1))), .inr (.inr (.inl (6,2))), .inr (.inr (.inl (7,0))), .inr (.inr (.inl (7,1))), .inr (.inr (.inl (7,2))), .inr (.inr (.inl (8,0))), .inr (.inr (.inl (8,1))), .inr (.inr (.inl (8,2))), .inr (.inr (.inl (9,0))), .inr (.inr (.inl (9,1))), .inr (.inr (.inl (9,2))), .inr (.inl (⟨0,by decide⟩,0,0)), .inr (.inl (⟨0,by decide⟩,0,1)), .inr (.inl (⟨0,by decide⟩,0,2)), .inr (.inl (⟨1,by decide⟩,0,0)), .inr (.inl (⟨1,by decide⟩,0,1)), .inr (.inl (⟨1,by decide⟩,0,2)), .inr (.inl (⟨2,by decide⟩,0,0)), .inr (.inl (⟨2,by decide⟩,0,1)), .inr (.inr (.inl (10,2))), .inr (.inr (.inl (10,0))), .inr (.inr (.inl (10,1))), .inr (.inl (⟨2,by decide⟩,0,2)), .inr (.inl (⟨3,by decide⟩,0,0)), .inr (.inl (⟨3,by decide⟩,0,1)), .inr (.inl (⟨3,by decide⟩,0,2)), .inr (.inl (⟨4,by decide⟩,0,0)), .inr (.inl (⟨4,by decide⟩,0,1)), .inr (.inl (⟨4,by decide⟩,0,2)), .inr (.inl (⟨5,by decide⟩,0,0)), .inr (.inl (⟨5,by decide⟩,0,1)), .inr (.inl (⟨5,by decide⟩,0,2)), .inr (.inl (⟨6,by decide⟩,0,0)), .inr (.inl (⟨6,by decide⟩,0,1)), .inr (.inl (⟨6,by decide⟩,0,2)), .inr (.inl (⟨7,by decide⟩,0,0)), .inr (.inl (⟨7,by decide⟩,0,1)), .inr (.inl (⟨7,by decide⟩,0,2))]
def extra := orderedExtra157 false cols y F
def reduced : Matrix (OrderedRows151 17 9 1 3 11 19) (Fin 3 × Fin 19) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 32) (Fin 17 × Fin 3) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate36W200
