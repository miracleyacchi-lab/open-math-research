import D8ArmH1552
import D8GaleRepresentatives1353
import GaleDonorElimination1522

namespace RectangularH3.D8Coordinate.Small1552
open Matrix Gale
noncomputable section
abbrev Dt := Fin 2
abbrev Ot := Fin 12
abbrev Et := Fin 57
abbrev Gt := Fin 8
abbrev Qt := Fin 49

private def pTab : Nat := 0xe37db5d33cb1e37db5d33cb1
private def rTab : Nat := 0xc2fbadb2baa9a279a59238a181f79d71b69961759551349140f38d30b289207185103081030beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040
def word (t w i : Nat) : Nat := (t >>> (w*i)) % 2^w
def mark (x : Dt ⊕ Ot) : Fin 57 :=
  Fin.castLE (by decide : 14 ≤ 57) (finSumFinEquiv x)
def Hnat (x : Dt ⊕ Ot) (e : Et) (k : Gt) : Nat :=
  D8Arm1552.hnat (mark x) e k
def H (x : Dt ⊕ Ot) : Matrix Et Gt GaleF1422 := D8Arm1552.sharedH (mark x)
abbrev L := RectangularH3.Case3aD8Gale.L2
def pi (d : Dt) (g : Gt) : Et := Fin.ofNat 57 (word pTab 6 (8*d.val+g.val))
def eta (d : Dt) (q : Qt) : Et := Fin.ofNat 57 (word rTab 6 (49*d.val+q.val))

theorem hL : ∀ d e : Dt, L d (.inl e) = if e=d then 1 else 0 := by decide +kernel
theorem hPi : ∀ (d : Dt) (g k : Gt), H (.inl d) (pi d g) k = if k=g then 1 else 0 := by decide +kernel
theorem split_pi_eta : ∀ d : Dt, Function.Bijective (Sum.elim (pi d) (eta d)) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel
theorem cast_Hnat (x : Dt ⊕ Ot) (e : Et) (k : Gt) :
    (Hnat x e k : ZMod 1009) = H x e k := rfl
#print axioms hL
#print axioms hPi
#print axioms split_pi_eta
#print axioms cast_Hnat
end
end RectangularH3.D8Coordinate.Small1552
