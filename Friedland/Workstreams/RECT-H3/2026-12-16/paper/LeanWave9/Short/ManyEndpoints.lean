import ManySlots

namespace RectangularH3.ShortEdges.Many
open scoped BigOperators

variable {ell q k u : ℕ}

def side (t : Fin (q-ell) × Bool) : Fin (q-ell) ⊕ Fin (q-ell) :=
  if t.2 then .inr t.1 else .inl t.1

theorem side_inj : Function.Injective (side (q:=q) (ell:=ell)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  cases x <;> cases y <;> simp_all [side]

def endSlot (hk : 0<k)
    (f : (Fin (q-ell) ⊕ Fin (q-ell)) ≃ PSlot ell u k) :
    ((Fin (q-ell) ⊕ Fin ell) × Bool) → Slot ell u k
  | (.inl t,s) => assign hk (f (side (t,s)))
  | (.inr i,s) => reserved hk i s

theorem leftover_low (hk : 0<k) (s : PSlot ell u k) (i : Fin ell)
    (h : (assign hk s).1=lo i) : (assign hk s).2.val < k-1 := by
  rcases s with ⟨p|p,u⟩
  · cases ht : half hk u with
    | inl l =>
      rw [assign_low_eq hk p u l ht]
      exact l.isLt
    | inr l => rw [assign_high_eq hk p u l ht] at h; simp [hi,lo] at h
  · simp only [assign,ex,lo,reduceCtorEq] at h

theorem leftover_high (hk : 0<k) (s : PSlot ell u k) (i : Fin ell)
    (h : (assign hk s).1=hi i) : (assign hk s).2.val < k := by
  rcases s with ⟨p|p,u⟩
  · cases ht : half hk u with
    | inl l => rw [assign_low_eq hk p u l ht] at h; simp [hi,lo] at h
    | inr l =>
      rw [assign_high_eq hk p u l ht]
      exact l.isLt
  · simp only [assign,ex,hi,Sum.inr.injEq,reduceCtorEq] at h

theorem reserved_inj (hk : 0<k) :
    Function.Injective (fun p : Fin ell × Bool => reserved (u:=u) hk p.1 p.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hh := congrArg (fun s : Slot ell u k => s.1) h
  cases x <;> cases y <;> simp only [reserved,lo,hi,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hh
  · exact Prod.ext hh rfl
  · exact Prod.ext ((finRotate ell).injective hh) rfl

theorem assign_ne_reserved (hk : 0<k) (s : PSlot ell u k) (i : Fin ell) (b : Bool) :
    assign hk s ≠ reserved hk i b := by
  intro h
  have h₁ := congrArg (fun t : Slot ell u k => t.1) h
  have h₂ := congrArg (fun t : Slot ell u k => t.2.val) h
  cases b
  · simp only [reserved] at h₁ h₂
    have hh := leftover_high hk s _ h₁
    omega
  · simp only [reserved] at h₁ h₂
    have hh := leftover_low hk s _ h₁
    omega

theorem endSlot_inj (hk : 0<k)
    (f : (Fin (q-ell) ⊕ Fin (q-ell)) ≃ PSlot ell u k) :
    Function.Injective (endSlot (q:=q) hk f) := by
  rintro ⟨x|x,i⟩ ⟨y|y,j⟩ hh
  · have he := side_inj (f.injective (assign_inj hk hh))
    exact Prod.ext (congrArg (fun p : Fin (q-ell) × Bool => Sum.inl p.1) he)
      (congrArg (fun p : Fin (q-ell) × Bool => p.2) he)
  · exact False.elim (assign_ne_reserved hk _ _ _ hh)
  · exact False.elim (assign_ne_reserved hk _ _ _ hh.symm)
  · have he : (x,i)=(y,j) := @reserved_inj ell k u hk (x,i) (y,j) hh
    exact Prod.ext (congrArg (fun p : Fin ell × Bool => Sum.inr p.1) he)
      (congrArg (fun p : Fin ell × Bool => p.2) he)

theorem rotate_not_self (h : 2≤ell) (i : Fin ell) : finRotate ell i ≠ i := by
  cases ell with
  | zero => omega
  | succ n =>
    have hv (j : Fin (n+1)) : (finRotate (n+1) j).val =
        if j.val = n then 0 else j.val + 1 := by
      rw [coe_finRotate]
      simp [Fin.ext_iff]
    intro e
    have hh := congrArg Fin.val e
    rw [hv] at hh
    split at hh <;> omega

theorem endSlot_loopless (hk : 0<k)
    (f : (Fin (q-ell) ⊕ Fin (q-ell)) ≃ PSlot ell u k)
    (hf : ∀ t, (f (.inl t)).1 ≠ (f (.inr t)).1) (t : Fin (q-ell) ⊕ Fin ell) :
    (endSlot hk f (t,false)).1 ≠ (endSlot hk f (t,true)).1 := by
  cases t with
  | inl i =>
    intro he
    have hx := congrArg (part (ell:=ell) (u:=u)) he
    change part (assign hk (f (.inl i))).1 = part (assign hk (f (.inr i))).1 at hx
    rw [assign_part,assign_part] at hx
    exact hf i hx
  | inr i =>
    simp [endSlot,reserved,lo,hi]

end RectangularH3.ShortEdges.Many
