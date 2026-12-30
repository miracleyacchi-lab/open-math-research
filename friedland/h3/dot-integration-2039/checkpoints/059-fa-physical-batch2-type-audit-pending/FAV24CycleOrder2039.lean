import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

namespace RectangularH3.FA2039S

/-- The actual successor on a cyclic physical owner list. -/
def nextOwner2039 {a : ℕ} (i : Fin a) : Fin a :=
  ⟨if i.val+1<a then i.val+1 else 0,by split <;> omega⟩

theorem nextOwner_noFix2039 {a : ℕ} (ha : 2≤a) (i : Fin a) : nextOwner2039 i≠i := by
  intro h
  have h := congrArg Fin.val h
  unfold nextOwner2039 at h
  simp only at h
  split at h <;> omega

/-- True order g−1,g−2,...,g+1, expressed without abstract unrelated
owner identities. -/
def reverseOwner2039 {a : ℕ} (g : Fin a) (j : Fin (a-1)) : Fin a :=
  ⟨if j.val<g.val then g.val-j.val-1 else a+g.val-j.val-1,by split <;> omega⟩

theorem reverseOwner_inj2039 {a : ℕ} (g : Fin a) :
    Function.Injective (reverseOwner2039 g) := by
  intro i j h
  apply Fin.ext
  have h := congrArg Fin.val h
  unfold reverseOwner2039 at h
  simp only at h
  split at h <;> split at h <;> omega

theorem reverseOwner_other2039 {a : ℕ} (g : Fin a) (i : Fin (a-1)) :
    reverseOwner2039 g i≠g := by
  intro h
  have h := congrArg Fin.val h
  unfold reverseOwner2039 at h
  simp only at h
  split at h <;> omega

theorem reverseOwner_cover2039 {a : ℕ} (g i : Fin a) (different : i≠g) :
    ∃j:Fin (a-1), reverseOwner2039 g j=i := by
  have hne : i.val≠g.val := fun h=>different (Fin.ext h)
  by_cases h : i.val<g.val
  · let j : Fin (a-1) := ⟨g.val-i.val-1,by omega⟩
    refine ⟨j,Fin.ext ?_⟩
    change (if g.val-i.val-1<g.val then g.val-(g.val-i.val-1)-1
        else a+g.val-(g.val-i.val-1)-1)=i.val
    rw [if_pos (by omega)]
    omega
  · let j : Fin (a-1) := ⟨a+g.val-i.val-1,by omega⟩
    refine ⟨j,Fin.ext ?_⟩
    change (if a+g.val-i.val-1<g.val then g.val-(a+g.val-i.val-1)-1
        else a+g.val-(a+g.val-i.val-1)-1)=i.val
    rw [if_neg (by omega)]
    omega

theorem reverseOwnerEdge2039 {a : ℕ} (ha : 3≤a) (g : Fin a) (i : Fin (a-2)) :
    nextOwner2039 (reverseOwner2039 g (Fin.cast (by omega : a-2+1=a-1) i.succ)) =
      reverseOwner2039 g (Fin.cast (by omega : a-2+1=a-1) i.castSucc) := by
  apply Fin.ext
  unfold nextOwner2039 reverseOwner2039
  simp only [Fin.val_cast,Fin.val_succ,Fin.val_castSucc]
  split <;> split <;> split <;> omega

theorem reverseOwner_first2039 {a : ℕ} (ha : 2≤a) (g : Fin a) :
    nextOwner2039 (reverseOwner2039 g ⟨0,by omega⟩)=g := by
  apply Fin.ext
  unfold reverseOwner2039 nextOwner2039
  simp only
  split <;> split <;> omega

#print axioms nextOwner_noFix2039
#print axioms reverseOwner_inj2039
#print axioms reverseOwner_other2039
#print axioms reverseOwner_cover2039
#print axioms reverseOwnerEdge2039
#print axioms reverseOwner_first2039
end RectangularH3.FA2039S
