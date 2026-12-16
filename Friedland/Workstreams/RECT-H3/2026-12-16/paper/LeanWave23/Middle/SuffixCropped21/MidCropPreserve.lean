import MidCropSupply

namespace RectangularH3.Packet.Crop
open AllMask

theorem total_append (f : ℕ → ℕ) (o n : ℕ) :
    Mono.total f (o+n) = Mono.total f o + Mono.total (fun i => f (i+o)) n := by
  induction n with
  | zero => simp only [Nat.add_zero, Mono.total]
  | succ n ih =>
    rw [Nat.add_succ,Mono.total,ih,Mono.total,Nat.add_assoc,Nat.add_comm o n]

theorem prefix_width_zero {m d q o v : ℕ} {s : Bool}
    (h : prefixOK m d q o s = true) (hv : v<o) :
    width d q v s = 0 := by
  classical
  have hm := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).1
  have hempty : IsEmpty (Code d q v s) := ⟨fun u => by
    have hh := min_bound h (⟨v,hv.trans_le hm⟩ : Fin m) u
    exact (hv.not_ge) (hh.trans (min_le_right _ _))⟩
  exact (count_code d q v s).symm.trans (Fintype.card_eq_zero_iff.mpr hempty)

/-- Removing inactive ordinary rows costs no crossed-row credit. -/
theorem width_preserved {m d q o : ℕ} {s : Bool} (h : prefixOK m d q o s = true) :
    Mono.total (fun i => width d q (i+o) s) (m-o) =
      Mono.total (fun i => width d q i s) m := by
  have hm := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).1
  have clear : ∀ n≤o, Mono.total (fun i => width d q i s) n=0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [Mono.total,ih (by omega),prefix_width_zero h (by omega)]
  conv_rhs => rw [show m = o + (m-o) by omega, total_append, clear o le_rfl, Nat.zero_add]

#print axioms width_preserved
end RectangularH3.Packet.Crop
