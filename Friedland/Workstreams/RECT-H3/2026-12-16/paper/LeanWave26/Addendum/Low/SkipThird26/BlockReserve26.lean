import BlockCore26

namespace RectangularH3.OneSided.Many.TailActual.Skip
noncomputable section
open Fin.NatCast
open TailPlus (Wide Tail)
open TailFlex.Three (Q ord tag cross cross_ne)
variable {m n : ℕ} [NeZero m]

abbrev W (m n : ℕ) := Wide m n (Fin 1)

def qi : Q ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [Q,Tail,Fintype.card_sum])

def tint (m n : ℕ) [NeZero m] (q : Q) : Fin m := ((2*n+(qi q).val : ℕ) : Fin m)
def g (hm : 2≤m) : W m n → Fin m := Sum.elim (shade hm) (tint m n)

def owner (h : m≤2*n) (j : Fin m) : W m n :=
  .inl (atRow ⟨(Offset.prev m j).val,by have := (Offset.prev m j).isLt;omega⟩)

theorem owner_pal (hm : 2≤m) (h : m≤2*n) (j : Fin m) :
    g hm (owner h j)=Offset.prev m j := by
  let d := Offset.prev m j
  let v : Fin (2*n) := ⟨d.val,by have := d.isLt;omega⟩
  change shade hm (atRow v) = d
  rw [shade_at]
  exact Fin.ext (Nat.mod_eq_of_lt d.isLt)

theorem owner_safe (hm : 2≤m) (h : m≤2*n) (j : Fin m) (r : Fin m × Fin n) :
    embed hm h (.inr j) r ≠ owner h j := by
  intro e
  apply source_safe hm h j r _ _ (Sum.inl.inj e)
  exact Fin.ext (Nat.mod_eq_of_lt (Offset.prev m j).isLt)

theorem prev_lt (j : Fin m) (hj : j≠0) : (Offset.prev m j).val+1 < m := by
  have hp := (Offset.prev m j).isLt
  by_contra! he
  apply hj
  apply (Offset.prev m).injective
  have hz : Offset.prev m (0:Fin m)=(⟨m-1,by omega⟩ : Fin m) :=
    add_zero _
  rw [hz]
  exact Fin.ext (by dsimp; omega)

def second (w : m≤n+2) (j : Fin m) (hj : j≠0) : W m n :=
  if h : m+(Offset.prev m j).val < 2*n then .inl (atRow ⟨_,h⟩)
  else .inr (qi.symm ⟨m+(Offset.prev m j).val-2*n,by have := prev_lt j hj; omega⟩)

theorem second_pal (hm : 2≤m) (w : m≤n+2) (j : Fin m) (hj : j≠0) :
    g hm (second w j hj) = Offset.prev m j := by
  let d := Offset.prev m j
  have hd : ((m+d.val : ℕ) : Fin m) = d :=
    Fin.ext (by rw [Fin.val_natCast,Nat.add_mod_left,Nat.mod_eq_of_lt d.isLt])
  unfold second g
  split
  · simp only [Sum.elim_inl,shade_at]
    exact hd
  · rename_i e
    simp only [Sum.elim_inr,tint,Equiv.apply_symm_apply]
    rw [Nat.add_sub_of_le (le_of_not_gt e)]
    exact hd

theorem second_ne (h : m≤2*n) (w : m≤n+2) (j : Fin m) (hj : j≠0) :
    second w j hj ≠ owner h j := by
  intro e
  unfold second owner at e
  split at e
  · have hv := congrArg Fin.val (atRow_inj (Sum.inl.inj e))
    change m+(Offset.prev m j).val=(Offset.prev m j).val at hv
    have := NeZero.pos m
    omega
  · simp at e

theorem second_recv (w : m≤n+2) (j : Fin m) (hj : j≠0) (i : Fin n) :
    second w j hj ≠ .inl (.inr j,i) := by unfold second; split <;> simp [atRow]

theorem second_safe (hm : 2≤m) (h : m≤2*n) (w : m≤n+2) (j : Fin m) (hj : j≠0)
    (r : Fin m × Fin n) : second w j hj ≠ embed hm h (.inr j) r := by
  intro e
  unfold second at e
  split at e
  · apply source_safe hm h j r _ _ (Sum.inl.inj e.symm)
    apply Fin.ext
    rw [Fin.val_natCast]
    change (m+(Offset.prev m j).val)%m=(Offset.prev m j).val
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (Offset.prev m j).isLt]
  · simp [embed] at e

#print axioms second_pal
#print axioms second_safe
#print axioms owner_safe
end
end RectangularH3.OneSided.Many.TailActual.Skip
