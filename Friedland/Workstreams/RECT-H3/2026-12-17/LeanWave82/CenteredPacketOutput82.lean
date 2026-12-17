import CenteredFullProjection81

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r m n : ℕ} {K E : Fin a → ℕ}

/-- Identify the active packet in one genuine full projected row.
The input remains a full-donor kernel vector; only the displayed
output sum is restricted. -/
theorem full_charge_active_packet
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
    (packet : ∀ j, j∈A ↔ d (plan.mid j)=d i ∧ plan.mid j≠i) :
    (fun g : Slots K E => ∑ j∈A,
      (u j*((V (plan.mid j) g.1 - V i g.1)/(s (plan.mid j)-s i))) *
        ((P g.1).mulVec (y (plan.mid j)) g.2.1 *
         (Q g.1).mulVec (z i) g.2.2))
      ∈ (Packet.separated x y z f s V d).map (jointProj P Q) := by
  classical
  have H := full_charge_projected P Q x y z f s d V plan i he owner ho F hf u hu
  convert H using 1
  funext g
  calc
    _ = ∑ j∈A, if d (plan.mid j)=d i then
      (u j*((V (plan.mid j) g.1 - V i g.1)/(s (plan.mid j)-s i))) *
        ((P g.1).mulVec (y (plan.mid j)) g.2.1 *
         (Q g.1).mulVec (z i) g.2.2) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos ((packet j).mp hj).1]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ A)
      intro j _ hj
      by_cases h : plan.mid j=i
      · simp [h]
      have hd : d (plan.mid j)≠d i := fun e => hj ((packet j).mpr ⟨e,h⟩)
      simp only [if_neg hd]

#print axioms full_charge_active_packet
end
end RectangularH3.Centered.AmbientCharge
