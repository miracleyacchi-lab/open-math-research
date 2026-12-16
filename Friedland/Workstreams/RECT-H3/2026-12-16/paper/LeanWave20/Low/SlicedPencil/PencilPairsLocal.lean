import PencilHeadCuts
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Convert
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace RectangularH3.ShortPencil
noncomputable section
open scoped BigOperators

abbrev Axis (s d : ℕ) := Head s ⊕ Fin d
abbrev Ext (s d : ℕ) := (Fin d × Fin d) ⊕ ((Bool × Fin s × Fin d) ⊕ Fin d)

def e {I : Type*} [DecidableEq I] (i : I) : I → ℂ := fun j => if j=i then 1 else 0

def pencil {s : ℕ} (i : Head s) : Bool → ℂ
  | false => 1
  | true => (i.val:ℂ)

def ten {I J K : Type*} (x : I → ℂ) (y : J → ℂ) (z : K → ℂ) :
    I × J × K → ℂ := fun p => x p.1 * y p.2.1 * z p.2.2

def cell {I J K : Type*} [DecidableEq I] [DecidableEq J]
    (i : I) (j : J) (z : K → ℂ) : I × J × K → ℂ := ten (e i) (e j) z

theorem pencil_two {s : ℕ} {i j : Head s} (h : i≠j) (w : Bool → ℂ) :
    ∃ α β : ℂ, w = α • pencil i + β • pencil j := by
  have hne : (j.val:ℂ) - i.val ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h'
    apply h
    exact Fin.ext (by exact_mod_cast h'.symm)
  let β := (w true - i.val*w false)/((j.val:ℂ)-i.val)
  refine ⟨w false-β,β,?_⟩
  funext b
  cases b
  · simp [pencil]
  simp only [Pi.smul_apply,Pi.add_apply,pencil,smul_eq_mul]
  have H : β*((j.val:ℂ)-i.val)=w true-i.val*w false := div_mul_cancel₀ _ hne
  linear_combination -H

theorem cell_two {s : ℕ} {I J : Type*} [DecidableEq I] [DecidableEq J]
    (S : Submodule ℂ (I × J × Bool → ℂ)) (i : I) (j : J) {u v : Head s}
    (hne : u≠v) (hu : cell i j (pencil u) ∈ S) (hv : cell i j (pencil v) ∈ S)
    (w : Bool → ℂ) : cell i j w ∈ S := by
  obtain ⟨α,β,rfl⟩ := pencil_two hne w
  have H : cell i j (α • pencil u + β • pencil v) =
      α • cell i j (pencil u) + β • cell i j (pencil v) := by
    funext p
    simp only [cell,ten,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [H]
  exact S.add_mem (S.smul_mem _ hu) (S.smul_mem _ hv)

def xPattern {s d : ℕ} : Ext s d → Axis s d → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl (false,j,_)) => e (.inl (left s j false)) + e (.inl (left s j true))
  | .inr (.inl (true,_,i)) => e (.inr i)
  | .inr (.inr i) => e (.inl (last s)) + e (.inr i)

def yPattern {s d : ℕ} : Ext s d → Axis s d → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl (false,_,i)) => e (.inr i)
  | .inr (.inl (true,j,_)) => e (.inl (right s j false)) + e (.inl (right s j true))
  | .inr (.inr i) => e (.inl (first s)) + e (.inr i)

theorem all_cells {s d : ℕ} (hs : 0<s)
    (S : Submodule ℂ (Axis s d × Axis s d × Bool → ℂ))
    (ownL : ∀ u (j : Axis s d), cell (.inl u) j (pencil u) ∈ S)
    (ownR : ∀ (i : Axis s d) v, cell i (.inl v) (pencil v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (xPattern i) (yPattern i) w ∈ S) :
    ∀ (i j : Axis s d) w, cell i j w ∈ S := by
  have HH (u v : Head s) (w : Bool → ℂ) : cell (.inl u) (.inl v) w ∈ S := by
    by_cases h : u=v
    · subst v; exact ownD u w
    exact cell_two S _ _ h (ownL u _) (ownR _ v) w
  have EE (i j : Fin d) (w : Bool → ℂ) : cell (.inr i) (.inr j) w ∈ S :=
    outside (.inl (i,j)) w
  have LR (u v : Head s) (j : Fin d) (hne : u≠v)
      (H : ∀ w, cell (.inl u) (.inr j) w+cell (.inl v) (.inr j) w ∈ S) :
      ∀ w, cell (.inl u) (.inr j) w ∈ S ∧ cell (.inl v) (.inr j) w ∈ S := by
    intro w
    have hu : cell (.inl u) (.inr j) (pencil v) ∈ S :=
      (S.add_mem_iff_left (ownL v _)).mp (H (pencil v))
    have hv : cell (.inl v) (.inr j) (pencil u) ∈ S :=
      (S.add_mem_iff_right (ownL u _)).mp (H (pencil u))
    exact ⟨cell_two S _ _ hne (ownL u _) hu w,cell_two S _ _ hne.symm (ownL v _) hv w⟩
  have RL (u v : Head s) (i : Fin d) (hne : u≠v)
      (H : ∀ w, cell (.inr i) (.inl u) w+cell (.inr i) (.inl v) w ∈ S) :
      ∀ w, cell (.inr i) (.inl u) w ∈ S ∧ cell (.inr i) (.inl v) w ∈ S := by
    intro w
    have hu : cell (.inr i) (.inl u) (pencil v) ∈ S :=
      (S.add_mem_iff_left (ownR _ v)).mp (H (pencil v))
    have hv : cell (.inr i) (.inl v) (pencil u) ∈ S :=
      (S.add_mem_iff_right (ownR _ u)).mp (H (pencil u))
    exact ⟨cell_two S _ _ hne (ownR _ u) hu w,cell_two S _ _ hne.symm (ownR _ v) hv w⟩
  have PL (j : Fin s) (i : Fin d) (w : Bool → ℂ) :=
    LR (left s j false) (left s j true) i (pair_ne s j).1 (fun w => by
      have h := outside (.inr (.inl (false,j,i))) w
      convert h using 1
      funext p
      simp only [xPattern,yPattern,cell,ten,Pi.add_apply]
      ring) w
  have PR (j : Fin s) (i : Fin d) (w : Bool → ℂ) :=
    RL (right s j false) (right s j true) i (pair_ne s j).2 (fun w => by
      have h := outside (.inr (.inl (true,j,i))) w
      convert h using 1
      funext p
      simp only [xPattern,yPattern,cell,ten,Pi.add_apply]
      ring) w
  have rem (i : Fin d) (w : Bool → ℂ) :
      cell (.inl (last s)) (.inr i) w + cell (.inr i) (.inl (first s)) w ∈ S := by
    have h := S.add_mem (HH (last s) (first s) w) (EE i i w)
    apply (S.add_mem_iff_left h).mp
    convert outside (.inr (.inr i)) w using 1
    funext p
    simp only [xPattern,yPattern,cell,ten,Pi.add_apply]
    ring
  have hne : last s ≠ first s := by
    intro h
    have H := congrArg Fin.val h
    simp only [last,first] at H
    omega
  have LW (i : Fin d) (w : Bool → ℂ) : cell (.inl (last s)) (.inr i) w ∈ S :=
    cell_two S _ _ hne (ownL _ _) ((S.add_mem_iff_left (ownR _ _)).mp (rem i _)) w
  have RW (i : Fin d) (w : Bool → ℂ) : cell (.inr i) (.inl (first s)) w ∈ S :=
    cell_two S _ _ hne.symm (ownR _ _) ((S.add_mem_iff_right (ownL _ _)).mp (rem i _)) w
  rintro (i|i) (j|j) w
  · exact HH i j w
  · rcases left_cases i with rfl | ⟨k,rfl|rfl⟩
    · exact LW j w
    · exact (PL k j w).1
    · exact (PL k j w).2
  · rcases right_cases j with rfl | ⟨k,rfl|rfl⟩
    · exact RW i w
    · exact (PR k i w).1
    · exact (PR k i w).2
  · exact EE i j w

#print axioms all_cells
end
end RectangularH3.ShortPencil
