import CenteredPacketOutput82

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r m n : ℕ} {K E : Fin a → ℕ}

theorem full_charge_receiver_block
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ)
    (Q : ∀ g, Matrix (Fin (E g)) (Fin c) ℂ)
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (s d : Fin r → ℂ) (V : Packet.ListOf r a)
    (plan : Packet.Plan (Fin m) x f s) (i : Fin r)
    (he : ∀ j, plan.eval j=i)
    (owner : Fin n → Fin r) (ho : ∀ j, x (owner j)=f i)
    (F : Matrix (Fin b) (Fin (b-n)) ℂ)
    (hf : Packet.QuotientSplit (labelRows y owner) F)
    (u : Fin m → ℂ) (hu : vecMul u (labelRows y plan.mid*F)=0)
    (A : Finset (Fin m))
    (packet : ∀ j, j∈A ↔ d (plan.mid j)=d i ∧ plan.mid j≠i)
    (C : Finset (Fin a))
    (same : ∀ j∈A, ∀ g ∉ C, V (plan.mid j) g = V i g) :
    ∃ v : Slots K E → ℂ,
      v ∈ (Packet.separated x y z f s V d).map (jointProj P Q) ∧
      (∀ g : Slots K E, g.1 ∉ C → v g = 0) ∧
      ∀ g : Slots K E, g.1 ∈ C → v g = ∑ j∈A,
        (u j*((V (plan.mid j) g.1 - V i g.1)/(s (plan.mid j)-s i))) *
          ((P g.1).mulVec (y (plan.mid j)) g.2.1 *
           (Q g.1).mulVec (z i) g.2.2) := by
  classical
  let v : Slots K E → ℂ := fun g => ∑ j∈A,
    (u j*((V (plan.mid j) g.1 - V i g.1)/(s (plan.mid j)-s i))) *
      ((P g.1).mulVec (y (plan.mid j)) g.2.1 *
       (Q g.1).mulVec (z i) g.2.2)
  refine ⟨v, full_charge_active_packet P Q x y z f s d V plan i he
    owner ho F hf u hu A packet, ?_, fun _ _ => rfl⟩
  intro g h
  change (∑ j∈A, _) = 0
  exact Finset.sum_eq_zero fun j hj => by
    rw [same j hj g.1 h,sub_self,zero_div,mul_zero,zero_mul]

#print axioms full_charge_receiver_block
end
end RectangularH3.Centered.AmbientCharge
