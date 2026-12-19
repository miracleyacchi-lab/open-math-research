import CoreFanCert42W200Data
import CoreFanReducedFormula200
import CoreFanPackedInjective200

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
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
  ![.inr (.inr (.inl (0,0))), .inr (.inr (.inl (0,1))), .inr (.inr (.inl (1,0))), .inr (.inr (.inl (1,1))), .inr (.inr (.inl (2,0))), .inr (.inr (.inl (2,1))), .inr (.inr (.inl (3,0))), .inr (.inr (.inl (3,1))), .inr (.inr (.inl (4,0))), .inr (.inr (.inl (4,1))), .inr (.inr (.inl (5,0))), .inr (.inr (.inl (5,1))), .inr (.inr (.inl (6,0))), .inr (.inr (.inl (6,1))), .inr (.inr (.inl (7,0))), .inr (.inr (.inl (7,1))), .inr (.inr (.inl (8,0))), .inr (.inr (.inl (8,1))), .inr (.inr (.inl (9,0))), .inr (.inr (.inl (9,1))), .inr (.inr (.inl (10,0))), .inr (.inr (.inl (10,1))), .inr (.inr (.inl (11,0))), .inr (.inr (.inl (11,1))), .inr (.inr (.inl (12,0))), .inr (.inr (.inl (12,1))), .inr (.inr (.inl (13,0))), .inr (.inr (.inl (13,1))), .inr (.inr (.inl (14,0))), .inr (.inr (.inl (14,1))), .inr (.inr (.inl (15,0))), .inr (.inr (.inl (15,1))), .inr (.inr (.inl (16,0))), .inr (.inr (.inl (16,1))), .inr (.inr (.inl (17,0))), .inr (.inr (.inl (17,1))), .inr (.inr (.inl (18,0))), .inr (.inr (.inl (18,1))), .inr (.inl (⟨0,by decide⟩,0,0)), .inr (.inr (.inl (19,1))), .inr (.inr (.inl (19,0))), .inr (.inl (⟨0,by decide⟩,0,1)), .inr (.inl (⟨0,by decide⟩,1,0)), .inr (.inl (⟨0,by decide⟩,1,1)), .inr (.inl (⟨1,by decide⟩,0,0)), .inr (.inl (⟨1,by decide⟩,0,1)), .inr (.inl (⟨1,by decide⟩,1,0)), .inr (.inl (⟨1,by decide⟩,1,1)), .inr (.inl (⟨2,by decide⟩,0,0)), .inr (.inl (⟨2,by decide⟩,0,1)), .inr (.inl (⟨2,by decide⟩,1,0)), .inr (.inl (⟨2,by decide⟩,1,1)), .inr (.inr (.inl (20,0))), .inr (.inr (.inl (20,1))), .inr (.inl (⟨3,by decide⟩,0,0)), .inr (.inl (⟨3,by decide⟩,0,1)), .inr (.inl (⟨3,by decide⟩,1,0)), .inr (.inl (⟨3,by decide⟩,1,1)), .inr (.inl (⟨4,by decide⟩,0,0)), .inr (.inl (⟨4,by decide⟩,0,1)), .inr (.inl (⟨4,by decide⟩,1,0)), .inr (.inl (⟨4,by decide⟩,1,1)), .inr (.inl (⟨5,by decide⟩,0,0)), .inr (.inl (⟨5,by decide⟩,0,1)), .inr (.inl (⟨5,by decide⟩,1,1))]
def extra := orderedExtra157 false cols y F
def reduced : Matrix (OrderedRows151 17 9 2 2 21 13) (Fin 5 × Fin 13) (ZMod 1009) :=
  coreOrderedMatrix151 x y (fun i j d => F (i,j) d) extra * liftKernelColumns151 J
def target : Matrix (Fin 21) (Fin 17 × Fin 2) ℤ :=
  fun l ij => xtInt l ij.1 * ytInt l ij.2

end
end RectangularH3.FortyEight.SmallWide.Certificate42W200
