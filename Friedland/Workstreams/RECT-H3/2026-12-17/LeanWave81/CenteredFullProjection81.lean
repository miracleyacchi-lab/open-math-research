import CenteredOwnerCharge80
import PacketSeparate

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r m n : ℕ} {K E : Fin a → ℕ}

/-- Project the genuine separated row of the full donor kernel.
Every label retains its coefficient. Separation kills other-center
terms; the actual evaluation label has a zero numerator. -/
theorem full_charge_projected
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ)
    (Q : ∀ g, Matrix (Fin (E g)) (Fin c) ℂ)
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (s d : Fin r → ℂ) (V : Packet.ListOf r a)
    (plan : Packet.Plan (Fin m) x f s) (i : Fin r)
    (he : ∀ j, plan.eval j=i)
    (owner : Fin n → Fin r) (ho : ∀ j, x (owner j)=f i)
    (F : Matrix (Fin b) (Fin (b-n)) ℂ)
    (hf : Packet.QuotientSplit (labelRows y owner) F)
    (u : Fin m → ℂ) (hu : vecMul u (labelRows y plan.mid*F)=0) :
    (fun g : Slots K E => ∑ j, if d (plan.mid j)=d i then
      (u j*((V (plan.mid j) g.1 - V i g.1)/(s (plan.mid j)-s i))) *
        ((P g.1).mulVec (y (plan.mid j)) g.2.1 *
         (Q g.1).mulVec (z i) g.2.2)
      else 0) ∈ (Packet.separated x y z f s V d).map (jointProj P Q) := by
  classical
  have charge := actual_full_donor_charge x y z f s plan i he owner ho F hf u hu
  have mem := Packet.charge_separated x y z f s V plan d u charge
  refine Submodule.mem_map.mpr ⟨_,mem,?_⟩
  change jointProj P Q
    (∑ j, u j • Packet.innerDrift y z s V d (plan.eval j) (plan.mid j)) = _
  rw [map_sum]
  funext g
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [he j]
  by_cases hd : d (plan.mid j)=d i
  · simp only [Packet.innerDrift,hd,if_true,Packet.drift,map_smul,
      Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    have hbox : jointProj P Q
        (Packet.box (V (plan.mid j) - V i) (y (plan.mid j)) (z i)) g =
        (V (plan.mid j) g.1 - V i g.1) *
          ((P g.1).mulVec (y (plan.mid j)) g.2.1 * (Q g.1).mulVec (z i) g.2.2) :=
      proj_box P Q (V (plan.mid j) - V i) (y (plan.mid j)) (z i) g
    rw [hbox]
    ac_rfl
  · simp [Packet.innerDrift,hd]

#print axioms full_charge_projected
end
end RectangularH3.Centered.AmbientCharge
