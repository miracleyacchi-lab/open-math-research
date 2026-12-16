import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! A bidiagonal chain with one prescribed free coordinate; a final
shared projection removes all surviving coordinates simultaneously. -/
namespace RectangularH3.Wide29.Chain
open scoped BigOperators
variable {q d i : ℕ}

theorem sparse (hq : 0<q) (hi : i≤q) (X Y : Fin q → ℂ)
    (he : ∀ j l : Fin q, j.val+1=l.val → Y j=X l)
    (hz : ∀ j : Fin q, ((j.val : ℂ)-i)*X j+((j.val : ℂ)+1-i)*Y j=0) :
    ∀ j : Fin q, (j.val≠i → X j=0) ∧ (j.val+1≠i → Y j=0) := by
  let H (k : ℕ) := if h : k<q then X ⟨k,h⟩ else Y ⟨q-1,by omega⟩
  have hX (j : Fin q) : H j.val=X j := by simp [H,j.isLt]
  have hY (j : Fin q) : H (j.val+1)=Y j := by
    unfold H
    split
    · exact (he j _ rfl).symm
    · exact congrArg Y (Fin.ext (by simp; omega))
  let U (k : ℕ) := ((k : ℂ)-i)*H k
  have step (k : ℕ) (hk : k<q) : U k+U (k+1)=0 := by
    let j : Fin q := ⟨k,hk⟩
    change ((j.val:ℂ)-i)*H j.val+(((j.val+1:ℕ):ℂ)-i)*H (j.val+1)=0
    rw [hX j,hY j,Nat.cast_add,Nat.cast_one]
    exact hz j
  have reach : ∀ k : ℕ, k≤q → (U k=0 ↔ U 0=0) := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      rw [←ih (by omega)]
      have h := step k (by omega)
      constructor
      · intro h₁
        simpa only [h₁,add_zero] using h
      · intro h₁
        simpa only [h₁,zero_add] using h
  have h₀ := (reach i hi).mp (by simp [U])
  have vanish (k : ℕ) (hk : k≤q) (hne : k≠i) : H k=0 := by
    have h : ((k:ℂ)-i)*H k=0 := (reach k hk).mpr h₀
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
  intro j
  constructor
  · intro h; rw [←hX j]; exact vanish _ j.isLt.le h
  · intro h; rw [←hY j]; exact vanish _ j.isLt h

/-- Separate sparse supports k<d and a shared support d are incompatible
unless all entries vanish. There is no size bound on q. -/
theorem eliminate (hq : 0<q) (hd : d≤q) (X Y : Fin q → Fin d → ℂ)
    (he : ∀ j l : Fin q, j.val+1=l.val → ∀ k, Y j k=X l k)
    (hc : ∀ (j : Fin q) (k : Fin d), ((j.val:ℂ)-k.val)*X j k + ((j.val:ℂ)+1-k.val)*Y j k = 0)
    (hs : ∀ j : Fin q, ∑ k : Fin d,
      (((j.val:ℂ)-d)*X j k + ((j.val:ℂ)+1-d)*Y j k) = 0) :
    (∀ j k, X j k=0) ∧ (∀ j k, Y j k=0) := by
  have col (k : Fin d) := sparse hq (k.isLt.le.trans hd) (fun j => X j k) (fun j => Y j k)
    (fun j l h => he j l h k) (fun j => hc j k)
  have joint := sparse hq hd (fun j => ∑ k, X j k) (fun j => ∑ k, Y j k)
    (fun j l h => Finset.sum_congr rfl (fun k _ => he j l h k))
    (by intro j; rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]; exact hs j)
  constructor
  · intro j k
    by_cases h : j.val=k.val
    · have H := (joint j).1 (by omega)
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (by
        intro k' _ hne
        exact (col k' j).1 (by intro h'; exact hne (Fin.ext (h'.symm.trans h))))] at H
      exact H
    · exact (col k j).1 h
  · intro j k
    by_cases h : j.val+1=k.val
    · have H := (joint j).2 (by omega)
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (by
        intro k' _ hne
        exact (col k' j).2 (by intro h'; exact hne (Fin.ext (h'.symm.trans h))))] at H
      exact H
    · exact (col k j).2 h

#print axioms sparse
#print axioms eliminate
end RectangularH3.Wide29.Chain
