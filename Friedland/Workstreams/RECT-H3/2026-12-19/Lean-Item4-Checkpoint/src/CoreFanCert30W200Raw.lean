import CoreFanCert30W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate30W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 17) (i : Fin 14) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 17) (j : Fin 2) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 8) (i : Fin 14) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 8) (j : Fin 1) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 17) (i : Fin 14) : ZMod 1009 := xInt l i
def y (l : Fin 17) (j : Fin 2) : ZMod 1009 := yInt l j
def F : Matrix (Fin 14 × Fin 1) (Fin 6) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*1+ij.2.val) d.val
def J : Matrix (Fin 17) (Fin 5) (ZMod 1009) := jPack.matrix
def col : Fin 30 ≃ Fin 5 × Fin 6 := (@finProdFinEquiv 5 6).symm
def cols (i : Fin 1) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
def pick : Fin 30 → OrderedRows151 14 8 2 1 17 6 :=
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inl (1,0))), .inr (.inr (.inl (2,0))), .inr (.inr (.inl (3,0))), .inr (.inr (.inl (4,0))), .inr (.inr (.inl (5,0))), .inr (.inr (.inl (6,0))), .inr (.inr (.inl (7,0))), .inr (.inr (.inl (8,0))), .inr (.inr (.inl (9,0))), .inr (.inr (.inl (10,0))), .inr (.inr (.inl (11,0))), .inr (.inr (.inl (12,0))), .inr (.inr (.inl (13,0))), .inr (.inr (.inl (14,0))), .inr (.inl (⟨0,by decide⟩,0,0)), .inr (.inl (⟨0,by decide⟩,1,0)), .inr (.inl (⟨1,by decide⟩,0,0)), .inr (.inr (.inl (15,0))), .inr (.inl (⟨1,by decide⟩,1,0)), .inr (.inl (⟨2,by decide⟩,0,0)), .inr (.inl (⟨2,by decide⟩,1,0)), .inr (.inl (⟨3,by decide⟩,0,0)), .inr (.inl (⟨3,by decide⟩,1,0)), .inr (.inr (.inl (16,0))), .inr (.inl (⟨4,by decide⟩,0,0)), .inr (.inl (⟨4,by decide⟩,1,0)), .inr (.inl (⟨5,by decide⟩,0,0)), .inr (.inl (⟨5,by decide⟩,1,0)), .inr (.inl (⟨6,by decide⟩,0,0))]
def extra := orderedExtra157 false cols y F
def reduced : Matrix (OrderedRows151 14 8 2 1 17 6) (Fin 5 × Fin 6) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 8) (Fin 14 × Fin 1) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate30W200
