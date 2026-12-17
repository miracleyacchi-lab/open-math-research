import EarlyResidualPhysicalModulo96

namespace RectangularH3.EarlyTransport46

/-- Every original residual label lies in exactly one complete physical
packet, at exactly one offset. Prefix labels are not eligible here. -/
theorem residual_actual_packet_cover96 {P v q Q : ℕ} (hd : P ∣ q)
    (hQ : v+q=Q) (x : Fin Q) (hx : v≤x.val) :
    ∃! kt : Fin (q/P) × Fin P,
      x.val = v + P*kt.1.val + kt.2.val := by
  let rest : Fin q := ⟨x.val-v,by have h := x.isLt; omega⟩
  let kt := (batchNumber hd).symm rest
  have ht : (batchNumber hd kt).val = x.val-v := by
    exact congrArg Fin.val ((batchNumber hd).apply_symm_apply rest)
  refine ⟨kt,?_,?_⟩
  · change x.val = v+P*kt.1.val+kt.2.val
    calc
      x.val = v + (x.val-v) := by omega
      _ = v + (batchNumber hd kt).val := congrArg (v+·) ht.symm
      _ = v + P*kt.1.val + kt.2.val := by rw [residual_batch_coordinate96, Nat.add_assoc]
  · intro l hl
    apply (batchNumber hd).injective
    apply Fin.ext
    rw [residual_batch_coordinate96,ht]
    omega

#print axioms residual_actual_packet_cover96
end RectangularH3.EarlyTransport46
