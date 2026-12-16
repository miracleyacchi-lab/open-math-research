import PacketShiftTest
import PacketShiftPermute
import PacketCanonical

/-! # Direct reduction of the exact arithmetic certificate to the real H3 grid -/
namespace RectangularH3.Packet.Shift

variable {a b c r code : ℕ}

theorem cyclic (M T U N D : Fin a → ℕ) (ha : 4 ≤ a)
    (hr : ∑ i, M i = r) (hc : 0 < c)
    (hbody : ∀ i, Body b (M i) (M (finRotate a i)) (T i) (U i) (N i) (D i))
    (hwindow : ∀ i, let j := finRotate a i; let p := finRotate a j
      Window b c r (M (finRotate a p)) (M p) (D j) (T j) (U j) (N j) (D i) (T i) (U i)) :
    GridSpan a b c r := by
  let σ := finRotate a
  let τ := σ.trans (σ.trans σ)
  have h₁ (i : Fin a) : σ i ≠ i := (rotate_ne (by omega) i).1
  have h₂ (i : Fin a) : σ (σ i) ≠ i := (rotate_ne (by omega) i).2
  have h₃ (i : Fin a) : σ (σ (σ i)) ≠ i := Duo.third_ne ha i
  have he (i : Fin a) : σ.symm (τ i) = σ (σ i) := σ.symm_apply_apply _
  apply permuted M T U N D σ σ τ hr hc h₁
  · intro i
    rw [he]
    exact ⟨h₁ _,h₂ _,h₃ _,h₁ _,h₂ _,h₁ _⟩
  · exact hbody
  intro i
  rw [he]
  exact hwindow i

theorem step_val (ha : 4 ≤ a) (i : Fin a) :
    (finRotate a i).val = step a i.val := by
  let : NeZero a := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < a)]
  rfl

theorem sound {i : ℕ} (ht : tick a b c r code i = true) :
    Body b (mass a r i) (mass a r (step a i)) (redSize code i) (blueSize a r code i)
      (monoSize code i) (deg a b r i) ∧
    Window b c r (mass a r (step a (step a (step a i)))) (mass a r (step a (step a i)))
      (deg a b r (step a i)) (redSize code (step a i)) (blueSize a r code (step a i))
      (monoSize code (step a i)) (deg a b r i) (redSize code i) (blueSize a r code i) := by
  simpa only [tick,bodyOK,windowOK,fitsOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Nat.ble_eq,Nat.lt_iff_add_one_le,and_assoc,Body,Window,Fits] using ht

theorem gate (ha : 4 ≤ a) (hc : 0 < c) (h : check a b c code = true) :
    GridSpan a b c (expected a b c) := by
  let r := Atlas.rank a b c
  have hr : expected a b c = r := by rw [expected,Nat.ceilDiv_eq_add_pred_div]; rfl
  rw [hr]
  have hp (i : Fin a) := sound (Atlas.every_ok (p:=tick a b c r code) h i.val i.isLt)
  apply cyclic (fun i : Fin a => mass a r i.val) (fun i => redSize code i.val)
    (fun i => blueSize a r code i.val) (fun i => monoSize code i.val)
    (fun i => deg a b r i.val) ha (count_sum (by omega) r) hc
  · intro i
    rw [step_val ha]; exact (hp i).1
  intro i
  dsimp only
  simp only [step_val ha]
  exact (hp i).2

theorem grid_13_14_30 : GridSpan 13 14 30 (expected 13 14 30) :=
  gate (by decide) (by decide) test_key

#print axioms gate
#print axioms grid_13_14_30

end RectangularH3.Packet.Shift
