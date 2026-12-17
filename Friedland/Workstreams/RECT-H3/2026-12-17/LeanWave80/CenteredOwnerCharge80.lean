import CenteredProjectionMatrix78
import PacketCharges
import PacketQuotient

/-! Lifting one actual successor-kernel vector to its own middle span. -/
namespace RectangularH3.Centered.AmbientCharge
open Matrix

noncomputable section

variable {a b c r : ℕ}

/-- The actual coefficient vector killed by the successor quotient
lifts inside the ordinary tangent image, via the labels of that
very successor. One cannot substitute an abstract kernel of the
same dimension. -/
theorem actual_owner_sum {J : Type*} [Fintype J] {m s : ℕ}
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (f : Packet.Coords a)
    (mid : J → Fin r) (e : J ≃ Fin m) (owner : Fin s → Fin r)
    (howner : ∀ j, x (owner j)=f)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (hf : Packet.QuotientSplit (labelRows y owner) F)
    (u : J → ℂ) (hu : vecMul (u ∘ e.symm) (labelRows y (mid ∘ e.symm)*F)=0) :
    (∑ j, u j • y (mid j)) ∈ Packet.ownerSpan x y f := by
  have hc : vecMul (u ∘ e.symm) (labelRows y (mid ∘ e.symm)) =
      ∑ j, u j • y (mid j) := by
    rw [vecMul_labelRows, ← e.sum_comp]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  have hF : vecMul (∑ j, u j • y (mid j)) F=0 := by
    rw [←hc,Matrix.vecMul_vecMul]
    exact hu
  obtain ⟨v,hv⟩ := (Packet.QuotientSplit.exact hf _).mp hF
  rw [←hv,vecMul_labelRows]
  exact (Packet.ownerSpan x y f).sum_mem fun j _ =>
    (Packet.ownerSpan x y f).smul_mem _
      (Submodule.subset_span ⟨owner j,howner j,rfl⟩)

/-- All M donor coefficients are retained, including the evaluation
label. The actual full-pivot relation is witnessed by the successor
middle span; no zero-extension from a packet kernel is required. -/
theorem actual_full_donor_charge {m s : ℕ}
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (slopes : Fin r → ℂ)
    (plan : Packet.Plan (Fin m) x f slopes) (i : Fin r)
    (eval_eq : ∀ j, plan.eval j=i)
    (owner : Fin s → Fin r) (howner : ∀ j, x (owner j)=f i)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (hf : Packet.QuotientSplit (labelRows y owner) F)
    (u : Fin m → ℂ) (hu : vecMul u (labelRows y plan.mid*F)=0) :
    u ∈ Packet.charges x y z f slopes plan := by
  have hF : vecMul (∑ j, u j • y (plan.mid j)) F=0 := by
    rw [←vecMul_labelRows,Matrix.vecMul_vecMul]
    exact hu
  obtain ⟨v,hv⟩ := (Packet.QuotientSplit.exact hf _).mp hF
  apply Packet.kernel_charge x y z f slopes plan i u (fun j _ => eval_eq j)
  rw [←hv,vecMul_labelRows]
  exact (Packet.ownerSpan x y (f i)).sum_mem fun j _ =>
    (Packet.ownerSpan x y (f i)).smul_mem _
      (Submodule.subset_span ⟨owner j,howner j,rfl⟩)

/-- The evaluation coordinate can be nonzero. Its contribution to
drift, rather than its full-pivot coefficient, vanishes. -/
theorem eval_drift_zero
    (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (s : Fin r → ℂ) (V : Packet.ListOf r a) (i : Fin r) (w : ℂ) :
    w • Packet.drift y z s V i i = 0 := by
  simp only [Packet.drift,sub_self,_root_.inv_zero,zero_smul,smul_zero]

#print axioms actual_full_donor_charge
#print axioms eval_drift_zero

#print axioms actual_owner_sum
end
end RectangularH3.Centered.AmbientCharge
