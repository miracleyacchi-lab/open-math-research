import NearExterior132
import Mathlib.Data.Finset.Preimage

/-! The checked numeric packet load is exactly the cardinality of the
physical selected ticket set. No rank result is inferred merely from
a sum of credits. -/
namespace RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near131 Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] {len : P → ℕ} {r e : ℕ}
variable (L : Layout P len r e)

theorem sum_loads_eq_tickets : (∑ h, L.load h) = Fintype.card L.Ticket := by
  classical
  let f := Equiv.sigmaFiberEquiv L.pos
  simpa only [Fintype.card_sigma, Layout.load] using Fintype.card_congr f

theorem tickets_eq_sum_middle :
    Fintype.card L.Ticket = ∑ p, ∑ v : Fin (len p), (L.middle p v).card := by
  classical
  simp only [Layout.Ticket,Fintype.card_sigma,Fintype.card_coe]

theorem load_eq_sum_middle (h : Fin e) :
    L.load h = ∑ p, ∑ v : Fin (len p), if L.seat p v = h then (L.middle p v).card else 0 := by
  classical
  let Q := Σ p : P, Σ v : {v : Fin (len p) // L.seat p v = h},
    {j : Fin (len p) // j ∈ L.middle p v.val}
  let f : L.At h ≃ Q :=
    { toFun := fun t => ⟨t.val.1, ⟨t.val.2.1, t.property⟩, t.val.2.2⟩
      invFun := fun t => ⟨⟨t.1,t.2.1.val,t.2.2⟩,t.2.1.property⟩
      left_inv := fun ⟨⟨_,_,_⟩,_⟩ => rfl
      right_inv := fun ⟨_,⟨_,_⟩,_⟩ => rfl }
  have h0 := Fintype.card_congr f
  rw [show L.load h = Fintype.card (L.At h) from rfl,h0]
  simp only [Q,Fintype.card_sigma,Fintype.card_coe]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype
    (Finset.univ.filter (fun v : Fin (len p) => L.seat p v = h))
    (fun v => by simp) (fun v => (L.middle p v).card)).symm

theorem layout_mass_of_derivative_counts (N K : ℕ)
    (deg : ∀ p, Fin (len p) → ℕ)
    (hdeg : ∀ p v, (L.middle p v).card = 1+deg p v)
    (bound : e*K ≤ N + ∑ p, ∑ v, deg p v) :
    e*K+Fintype.card (Σ p, Fin (len p)) ≤ N + ∑ h, L.load h := by
  classical
  rw [sum_loads_eq_tickets L,tickets_eq_sum_middle L,Fintype.card_sigma]
  simp only [hdeg,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul,Nat.mul_one]
  omega

private theorem one_patch_at_slot {m : ℕ} (base : Fin m ↪ Fin e)
    (w : Fin m → ℕ) (ν : Equiv.Perm (Fin e)) (h : Fin e) :
    (∑ v, if ν (base v) = h then w v else 0) =
      padPacket base w (ν.symm h) := by
  classical
  by_cases h0 : ν.symm h ∈ Set.range base
  · obtain ⟨i,hi⟩ := h0
    have he : ν (base i) = h := (congrArg ν hi).trans (ν.apply_symm_apply h)
    rw [← hi, Finset.sum_eq_single i]
    · rw [if_pos he]
      exact (base.injective.extend_apply _ _ _).symm
    · intro j _ hj
      have hne : ν (base j) ≠ h := fun hh => hj (base.injective (ν.injective (hh.trans he.symm)))
      rw [if_neg hne]
    · simp
  · rw [padPacket,Function.extend_apply' _ _ _ h0]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : ν (base i) ≠ h := fun he =>
      h0 ⟨i,(ν.symm_apply_apply (base i)).symm.trans (congrArg ν.symm he)⟩
    rw [if_neg hne]

theorem load_of_permuted_packets
    (base : ∀ p, Fin (len p) ↪ Fin e) (ν : P → Equiv.Perm (Fin e))
    (same : ∀ p v, L.seat p v = ν p (base p v)) (h : Fin e) :
    L.load h = ∑ p, padPacket (base p) (fun v => (L.middle p v).card) ((ν p).symm h) := by
  rw [load_eq_sum_middle]
  simp_rw [same,one_patch_at_slot]

#print axioms load_eq_sum_middle
#print axioms layout_mass_of_derivative_counts
#print axioms load_of_permuted_packets
end
end RectangularH3.SmallWide.Near132
