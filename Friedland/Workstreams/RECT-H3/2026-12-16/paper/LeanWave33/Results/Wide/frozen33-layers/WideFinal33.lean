import WidePrices33
import WideResidue33

/-! All integral full-charge layers beyond an explicit quadratic
boundary, with no condition on the parity or residue of the width.
This is not a claim of a complete field of PaperInputs. -/
namespace RectangularH3.Wide29
variable {a b c k n : ℕ}

theorem unrounded_layers (H : Strict a b c)
    (he : deficit a b c=b+(a-2)*k)
    (h : a*((a-2)*k)*((a-2)*k-(a-2)) < deficit a b c) :
    SpanAt a b c := by
  have ha := H.first
  have hm := (layer_owners H).1
  rw [he,Nat.add_sub_cancel_left] at hm
  have hk : 0<k := by
    by_contra! h
    rw [show k=0 by omega,Nat.mul_zero] at hm
    omega
  obtain ⟨hb,hc⟩ := layers_fit H he
  have ht := Nat.div_pos hb.le hk
  have hd := Nat.mod_lt b hk
  have hq : b=b/k*k+b%k := by rw [Nat.mul_comm,Nat.div_add_mod]
  rw [he] at h
  exact full_charge H ht he hq
    ((residue_payment ha ht hd hq hc).trans
      (Nat.mul_le_mul_left _ (residue_floor H he hm h)))

/-- Equivalent axis-only wrapper. For each fixed k, all sufficiently
wide lines E=b+(a−2)k are included, with k itself unbounded. -/
theorem layer_test (H : Strict a b c) (hm : a-2∣deficit a b c-b)
    (h : let n := deficit a b c-b; a*n*(n-(a-2)) < deficit a b c) :
    SpanAt a b c := by
  obtain ⟨k,hk⟩ := hm
  have ha := H.first
  have hl := (layer_owners H).1
  apply unrounded_layers (k:=k) H (by omega)
  rw [←hk]
  exact h

#print axioms unrounded_layers
#print axioms layer_test
end RectangularH3.Wide29
