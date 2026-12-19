import CoreFanCert23W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def xInt (l : Fin 26) (i : Fin 14) : ℤ := xPack.digit l.val i.val
def yInt (l : Fin 26) (j : Fin 3) : ℤ := yPack.digit l.val j.val
def xtInt (l : Fin 9) (i : Fin 14) : ℤ := xtPack.digit l.val i.val
def ytInt (l : Fin 9) (j : Fin 1) : ℤ := ytPack.digit l.val j.val
def x (l : Fin 26) (i : Fin 14) : ZMod 1009 := xInt l i
def y (l : Fin 26) (j : Fin 3) : ZMod 1009 := yInt l j
def F : Matrix (Fin 14 × Fin 1) (Fin 5) (ZMod 1009) :=
  fun ij d => fPack.digit (ij.1.val*1+ij.2.val) d.val
def J : Matrix (Fin 26) (Fin 8) (ZMod 1009) := jPack.matrix
def col : Fin 40 ≃ Fin 8 × Fin 5 := (@finProdFinEquiv 8 5).symm
def cols (i : Fin 1) : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
def pick : Fin 40 → OrderedRows151 14 8 3 1 26 5 :=
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inl (1,0))), .inr (.inr (.inl (2,0))), .inr (.inr (.inl (3,0))), .inr (.inr (.inl (4,0))), .inr (.inr (.inl (5,0))), .inr (.inr (.inl (6,0))), .inr (.inr (.inl (7,0))), .inr (.inr (.inl (8,0))), .inr (.inr (.inl (9,0))), .inr (.inr (.inl (10,0))), .inr (.inr (.inl (11,0))), .inr (.inr (.inl (12,0))), .inr (.inr (.inl (13,0))), .inr (.inr (.inl (14,0))), .inr (.inr (.inl (15,0))), .inr (.inr (.inl (16,0))), .inr (.inr (.inl (17,0))), .inr (.inr (.inl (18,0))), .inr (.inr (.inl (19,0))), .inr (.inr (.inl (20,0))), .inr (.inr (.inl (21,0))), .inr (.inr (.inl (22,0))), .inr (.inl (⟨0,by decide⟩,0,0)), .inr (.inl (⟨0,by decide⟩,1,0)), .inr (.inr (.inl (23,0))), .inr (.inl (⟨0,by decide⟩,2,0)), .inr (.inl (⟨1,by decide⟩,0,0)), .inr (.inl (⟨1,by decide⟩,1,0)), .inr (.inl (⟨1,by decide⟩,2,0)), .inr (.inr (.inl (24,0))), .inr (.inl (⟨2,by decide⟩,0,0)), .inr (.inl (⟨2,by decide⟩,1,0)), .inr (.inl (⟨2,by decide⟩,2,0)), .inr (.inl (⟨3,by decide⟩,0,0)), .inr (.inr (.inl (25,0))), .inr (.inl (⟨3,by decide⟩,1,0)), .inr (.inl (⟨3,by decide⟩,2,0)), .inr (.inl (⟨4,by decide⟩,0,0)), .inr (.inl (⟨4,by decide⟩,1,0))]
def extra := orderedExtra157 false cols y F
def reduced : Matrix (OrderedRows151 14 8 3 1 26 5) (Fin 8 × Fin 5) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 9) (Fin 14 × Fin 1) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate23W200
