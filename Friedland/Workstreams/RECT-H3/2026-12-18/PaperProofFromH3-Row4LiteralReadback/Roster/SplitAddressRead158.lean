import SplitRoster158

namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split153

variable {a r : ℕ} {M : Fin a → ℕ}
variable (R : (Σ i,Fin (M i)) ≃ Fin r)
variable (w q : Fin a → ℕ) (paint : ∀ i,Fin (M i) → Fin a)

@[simp] theorem split_packet_at (i : Fin a) (l : Fin (M i)) :
    (withSplitAddress R w q paint).packet (R ⟨i,l⟩) =
      2*i.val+(if l.val<w i+q i then 0 else 1) := by
  exact congrArg (fun u : Σ i,Fin (M i) =>
    2*u.1.val+(if u.2.val<w u.1+q u.1 then 0 else 1)) (R.symm_apply_apply ⟨i,l⟩)

@[simp] theorem split_tail_at (i : Fin a) (l : Fin (M i)) :
    (withSplitAddress R w q paint).tail (R ⟨i,l⟩) =
      (if w i≤l.val ∧ l.val<w i+q i then some (l.val-w i+1) else none) := by
  exact congrArg (fun u : Σ i,Fin (M i) =>
    if w u.1≤u.2.val ∧ u.2.val<w u.1+q u.1 then some (u.2.val-w u.1+1) else none)
    (R.symm_apply_apply ⟨i,l⟩)

@[simp] theorem split_paint_at (i : Fin a) (l : Fin (M i)) :
    (withSplitAddress R w q paint).ink (R ⟨i,l⟩) = axis (paint i l) := by
  exact congrArg (fun u : Σ i,Fin (M i) => axis (paint u.1 u.2)) (R.symm_apply_apply ⟨i,l⟩)

theorem split_core_role_read (i : Fin a) (v l : Fin (M i)) (hne : l≠v)
    (hv : v.val<w i) (hl : l.val<w i) :
    (withSplitAddress R w q paint).atCore (R ⟨i,v⟩) (R ⟨i,l⟩) =
      .core (R ⟨i,l⟩).val (axis (paint i l)) := by
  have hn : R ⟨i,l⟩ ≠ R ⟨i,v⟩ := by
    intro hh
    have h := congrArg (fun (u : Σ i,Fin (M i)) => u.2.val) (R.injective hh)
    exact hne (Fin.ext h)
  have hvl : v.val<w i+q i := by omega
  have hll : l.val<w i+q i := by omega
  simp [SplitAddress.atCore,hn,hvl,hll,show ¬w i≤l.val by omega]

theorem split_earlier_tail_role_read (i : Fin a) (v l : Fin (M i)) (hne : l≠v)
    (hv : w i≤v.val ∧ v.val<w i+q i) (hl : w i≤l.val ∧ l.val<w i+q i) :
    (withSplitAddress R w q paint).atTail (R ⟨i,v⟩) (R ⟨i,l⟩) =
      .tail (l.val-w i+1) (axis (paint i l)) := by
  have hn : R ⟨i,l⟩ ≠ R ⟨i,v⟩ := by
    intro hh
    have h := congrArg (fun (u : Σ i,Fin (M i)) => u.2.val) (R.injective hh)
    exact hne (Fin.ext h)
  simp [SplitAddress.atTail,hn,hv.2,hl]

theorem split_core_role_at_tail_read (i : Fin a) (v l : Fin (M i))
    (hv : w i≤v.val ∧ v.val<w i+q i) (hl : l.val<w i) :
    (withSplitAddress R w q paint).atTail (R ⟨i,v⟩) (R ⟨i,l⟩) =
      .core (slopeAt (R ⟨i,l⟩).val) (fun ρ => ρ^(R ⟨i,l⟩).val • axis (paint i l)) := by
  have hn : R ⟨i,l⟩ ≠ R ⟨i,v⟩ := by
    intro hh
    have h := congrArg (fun (u : Σ i,Fin (M i)) => u.2.val) (R.injective hh)
    change l.val=v.val at h
    omega
  have hll : l.val<w i+q i := by omega
  simp [SplitAddress.atTail,hn,hv.2,hll,show ¬w i≤l.val by omega]

#print axioms split_core_role_at_tail_read
end RectangularH3.SmallWide.Split158
