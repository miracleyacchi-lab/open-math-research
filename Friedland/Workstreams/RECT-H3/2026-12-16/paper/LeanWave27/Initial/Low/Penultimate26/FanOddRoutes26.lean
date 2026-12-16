import FanOddMap26
import TailActualData

namespace RectangularH3.OneSided.Many.Fan.Odd
noncomputable section
open TailActual.TopExceptional (M last ordinaryAt)
open _root_.RectangularH3.OneSided.Many.Fan.Uniform (B T Q W colIndex)
set_option linter.unusedSectionVars false
variable {n : ℕ}

def ordinary (hn : 0<n) (q : D n) :
    TailActual.Route (ord hn q) (tint hn) (tag hn) where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  core := ⟨row hn _,row_inj hn _⟩
  coreColors := row_color hn _
  coreReceivers := row_no_recv hn _
  donorSafe := row_ord_safe hn q
  send := ⟨fun t => .inr (send hn q t),fun _ _ e => (send hn q).injective (Sum.inr.inj e)⟩
  color := ⟨code hn ∘ send hn q,(code hn).injective.comp (send hn q).injective⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun t e => send_ne hn q t (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun t r e => send_safe hn q t (row_tail hn _ _ r e.symm).symm

def oc (hn : 0<n) (j : Fin 2) : Option (B n) → Fin (M n) :=
  Uniform.ownerColor (pen hn) j

theorem oc_ne_last (hn : 0<n) (j : Fin 2) (x : Option (B n)) :
    oc hn j x ≠ last n := by
  intro e
  have hv := congrArg Fin.val e
  change 2*(colIndex (pen hn) x).val+j.val=2*n at hv
  have := (colIndex (pen hn) x).isLt
  omega

def pt (hn : 0<n) (j : Fin 2) (x : Option (B n)) : P n :=
  if (colIndex (pen hn) x).val=0 then .inl (first hn j)
  else .inr ((code hn).symm (oc hn j x))

theorem pt_color (hn : 0<n) (j : Fin 2) (x : Option (B n)) :
    tint hn (pt hn j x)=oc hn j x := by
  unfold pt
  split
  · rename_i e
    change group (first hn j)=_
    rw [first_color]
    apply Fin.ext
    change j.val=2*(colIndex (pen hn) x).val+j.val
    rw [e,mul_zero,zero_add]
  · exact Equiv.apply_symm_apply _ _

theorem pt_mark (hn : 0<n) (j : Fin 2) (x : Option (B n)) :
    dep hn (oc hn j x)=.inr (idx hn j) := by
  apply congrArg Sum.inr
  apply congrArg (idx hn)
  apply Fin.ext
  change (2*(colIndex (pen hn) x).val+j.val)%2=j.val
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem pt_safe (hn : 0<n) (j : Fin 2) (x : Option (B n))
    (r : Fin (M n) × Fin n) :
    row hn (.inr (idx hn j)) r ≠ pt hn j x := by
  unfold pt
  split
  · exact first_safe hn j r
  · intro e
    exact oc_ne_last hn j x ((code hn).symm.injective (row_tail hn _ _ r e).symm)

theorem pt_send (hn : 0<n) (j : Fin 2) (x : Option (B n)) :
    Sum.inr ((code hn).symm (asFin hn j)) ≠ pt hn j x := by
  intro e
  unfold pt at e
  split at e
  · simp at e
  · rename_i he
    have h := congrArg Fin.val ((code hn).symm.injective (Sum.inr.inj e))
    change j.val=2*(colIndex (pen hn) x).val+j.val at h
    omega

theorem send_row (hn : 0<n) (j : Fin 2) (r : Fin (M n) × Fin n) :
    Sum.inr ((code hn).symm (asFin hn j)) ≠ row hn (.inr (idx hn j)) r := by
  intro e
  have he : last n=asFin hn j := (code hn).symm.injective (row_tail hn _ _ r e.symm)
  have hv := congrArg Fin.val he
  change 2*n=j.val at hv
  omega

def dependent (hn : 0<n) (j : Fin 2) :
    Route (.inr (idx hn j)) (tint hn) (tag hn) where
  owner := pt hn j
  diff := by
    intro x y e
    change tint hn (pt hn j x)=tint hn (pt hn j y) at e
    rw [pt_color,pt_color] at e
    exact Uniform.owner_inj (pen hn) j e
  extraPair := by
    intro x
    change dep hn (tint hn (pt hn j x))=.inr (idx hn j)
    rw [pt_color,pt_mark]
  recvSafe := fun i x => by unfold pt;split <;> simp [first,ordinaryAt]
  core := ⟨row hn _,row_inj hn _⟩
  coreColors := row_color hn _
  coreReceivers := row_no_recv hn _
  donorSafe := fun r x => pt_safe hn j x r
  send := ⟨fun _ => .inr ((code hn).symm (asFin hn j)),fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => asFin hn j,fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => Equiv.apply_symm_apply _ _
  extraMarked := fun _ => by
    change dep hn (asFin hn j)=.inr (idx hn j)
    apply congrArg Sum.inr
    apply congrArg (idx hn)
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  ownerSafe := fun _ x => pt_send hn j x
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ r => send_row hn j r

open Classical in
def routes (hn : 0<n) (k : Bucket (M n)) :
    TailActual.Route k (tint hn) (tag hn) ⊕ Route k (tint hn) (tag hn) := by
  by_cases e : ∃ q, ord hn q=k
  · rw [←e.choose_spec]; exact .inl (ordinary hn e.choose)
  · have he := (ord_cover hn k).resolve_left e
    rw [he.choose_spec]; exact .inr (dependent hn he.choose)

#print axioms ordinary
#print axioms dependent
#print axioms routes
end
end RectangularH3.OneSided.Many.Fan.Odd
