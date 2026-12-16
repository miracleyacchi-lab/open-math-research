import FourOwnerOddFirst
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.FourOwner
open scoped BigOperators

variable {a l : ℕ}

/-- Consecutive low/high/high/high groups. The possible surplus high owners
are at the end of the last group. -/
def oddSlot (ha : 4*l≤a) (i : Fin l) (j : Fin 4) : Fin a :=
  ⟨4*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

theorem slot_equal (ha : 4*l≤a) {i k : Fin l} {j t : Fin 4}
    (h : oddSlot ha i j=oddSlot ha k t) : i=k ∧ j=t := by
  have hval := congrArg Fin.val h
  change 4*i.val+j.val=4*k.val+t.val at hval
  have h₁ := j.isLt
  have h₂ := t.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem cycle_step {i : Fin l} {j t : Fin 4} (ha : 4*l≤a)
    (h : t.val=j.val+1) : finRotate a (oddSlot ha i j)=oddSlot ha i t := by
  have hn : a≠0 := (oddSlot ha i j).neZero.ne
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  apply Fin.ext
  rw [finRotate_apply,Fin.val_add_one (oddSlot ha i j)]
  have hh := (oddSlot ha i t).isLt
  have hn' : oddSlot ha i j≠Fin.last n := by
    intro hz
    have hm := congrArg Fin.val hz
    change 4*i.val+j.val=n at hm
    change 4*i.val+t.val<n+1 at hh
    omega
  rw [if_neg hn']
  change 4*i.val+j.val+1=4*i.val+t.val
  omega

def Low (ha : 4*l≤a) (k : Fin a) : Prop := ∃ i, k=oddSlot ha i 0

theorem low_rotate_iff (ha : 4*l≤a) (k : Fin a) :
    Low ha ((finRotate a).symm k) ↔ ∃ i, k=oddSlot ha i 1 := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [← cycle_step ha (i:=i) (show (1:Fin 4).val=(0:Fin 4).val+1 by decide),
      ← hi,Equiv.apply_symm_apply]
  · rintro ⟨i,rfl⟩
    refine ⟨i,?_⟩
    rw [← cycle_step ha (i:=i) (show (1:Fin 4).val=(0:Fin 4).val+1 by decide),
      Equiv.symm_apply_apply]

theorem no_low_after_low (ha : 4*l≤a) (k : Fin a) (hk : Low ha k) :
    ¬ Low ha ((finRotate a).symm k) := by
  rintro h
  obtain ⟨i,hi⟩ := hk
  obtain ⟨j,hj⟩ := (low_rotate_iff ha k).1 h
  exact (by decide : (0:Fin 4)≠1) (slot_equal ha (hi.symm.trans hj)).2

/-- For each low, its two donors come from the preceding group.
The receivers differ from the donor and its full receiver even
when there is exactly one low owner. -/
theorem odd_edges_allowed (ha : 4*l≤a) (i : Fin l) :
    let l₂ := oddSlot ha (finRotate l i) 0
    let h₁ := oddSlot ha i 1
    let h₂ := oddSlot ha i 2
    (l₂≠h₁ ∧ l₂≠finRotate a h₁) ∧
    (l₂≠h₂ ∧ l₂≠finRotate a h₂) ∧
    (h₁≠h₂ ∧ h₁≠finRotate a h₂) := by
  dsimp only
  rw [cycle_step ha (t:=(2:Fin 4)) (by decide),cycle_step ha (t:=(3:Fin 4)) (by decide)]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h
  · exact (by decide : (0:Fin 4)≠1) (slot_equal ha h).2
  · exact (by decide : (0:Fin 4)≠2) (slot_equal ha h).2
  · exact (by decide : (0:Fin 4)≠2) (slot_equal ha h).2
  · exact (by decide : (0:Fin 4)≠3) (slot_equal ha h).2
  · exact (by decide : (1:Fin 4)≠2) (slot_equal ha h).2
  · exact (by decide : (1:Fin 4)≠3) (slot_equal ha h).2

noncomputable def lowSet (ha : 4*l≤a) : Finset (Fin a) :=
  Finset.univ.map ⟨fun i => oddSlot ha i 0, fun _ _ h => (slot_equal ha h).1⟩

theorem lowSet_card (ha : 4*l≤a) : (lowSet ha).card=l := by
  classical
  simp [lowSet]

theorem lowSet_iff (ha : 4*l≤a) (k : Fin a) :
    k∈lowSet ha ↔ Low ha k := by
  classical
  unfold lowSet Low
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,hi.symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_univ i,hi.symm⟩

#print axioms no_low_after_low
#print axioms odd_edges_allowed
#print axioms lowSet_card
end RectangularH3.FourOwner
