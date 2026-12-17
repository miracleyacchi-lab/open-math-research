import StationaryFourierCapacity127
import Target
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Forall2
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fintype

/-! The checked scalar plan in the literal rank and the disjoint typed
index spaces expected by actual Fourier batches. No rank assertion. -/
namespace RectangularH3.FortyEight.Mixed
open scoped BigOperators Nat

theorem fourier_rank_expected129 {a b c : ℕ} (ha : 10 ≤ a) (hab : a ≤ b) :
    a * b - (a * b * L a b / (L a b + c)) = expected a b c := by
  have h := fourier_count_critical (c := c) ha hab
  have hd : a + b + c - 2 = a + b - 2 + c := by omega
  simpa only [expected, Nat.ceilDiv_eq_add_pred_div, L, hd] using h

theorem fourier_deficit_literal129 {a b c : ℕ} (ha : 10 ≤ a) (hab : a ≤ b) :
    deficit a b c = a * b * L a b / (L a b + c) := by
  rw [deficit, ← fourier_rank_expected129 ha hab]
  have he : a * b * L a b / (L a b + c) ≤ a * b := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (L a b + c)]
    exact Nat.mul_le_mul_left (a*b) (Nat.le_add_right (L a b) c)
  exact Nat.sub_sub_self he

def FourierCap129 (a b c e : ℕ) : ℕ := e * deficit a b c / b

def FourierLegal129 (a b c e : ℕ) : Prop :=
  let q := deficit a b c / b
  2*q+3 ≤ a ∨ (e < b ∧ q*e ≤ b ∧ q+3 ≤ a)

theorem fourier_literal_lists129 {a b c : ℕ}
    (ha : 10 ≤ a) (hs : Strict a b c) (hc : L a b < c) :
    0 < deficit a b c / b ∧ ∃ xs loads : List ℕ, xs.sum = c ∧
      loads.sum = expected a b c ∧
      (∀ e ∈ xs, 0 < e ∧ e ≤ b ∧ FourierLegal129 a b c e ∧
        FourierCap129 a b c e / e = deficit a b c / b ∧
        FourierCap129 a b c e < expected a b c) ∧
      List.Forall₂ (· ≤ ·) loads (xs.map (FourierCap129 a b c)) := by
  have h := stationary_fourier_critical_allocation ha hs.ordered₁ hc hs.upper
  have hr : (a*b*c+(L a b+c)-1)/(L a b+c) = expected a b c :=
    (fourier_count_critical (c := c) ha hs.ordered₁).symm.trans
      (fourier_rank_expected129 ha hs.ordered₁)
  have hcap : FourierCap129 a b c = (fun e => e * deficit a b c / b) := rfl
  simp only [hcap, FourierLegal129, fourier_deficit_literal129 ha hs.ordered₁, ← hr, L]
  exact h

/-- The order-preserving total coordinate decomposition is determined by
the size equalities, so empty loads add no artificial labels. -/
structure FourierAllocation129 (a b c : ℕ) where
  n : ℕ
  width : Fin n → ℕ
  load : Fin n → ℕ
  width_sum : (∑ i, width i) = c
  load_sum : (∑ i, load i) = expected a b c
  qpos : 0 < deficit a b c / b
  width_pos : ∀ i, 0 < width i
  width_le : ∀ i, width i ≤ b
  legal : ∀ i, FourierLegal129 a b c (width i)
  quotient : ∀ i, FourierCap129 a b c (width i) / width i = deficit a b c / b
  cap_lt : ∀ i, FourierCap129 a b c (width i) < expected a b c
  fits : ∀ i, load i ≤ FourierCap129 a b c (width i)

namespace FourierAllocation129

theorem exists_of_strict {a b c : ℕ} (ha : 10 ≤ a)
    (hs : Strict a b c) (hc : L a b < c) :
    Nonempty (FourierAllocation129 a b c) := by
  obtain ⟨hq,xs,loads,hx,hl,hlegal,hfits⟩ := fourier_literal_lists129 ha hs hc
  have he : xs.length = loads.length := by simpa only [List.length_map] using hfits.length_eq.symm
  let width (i : Fin xs.length) := xs.get i
  let load (i : Fin xs.length) := loads.get (Fin.cast he i)
  have hw : List.ofFn width = xs := List.ofFn_get xs
  have hl' : (∑ i, load i) = loads.sum := by
    calc
      _ = ∑ i : Fin loads.length, loads.get i :=
        Fintype.sum_equiv (finCongr he) _ _ (fun _ => rfl)
      _ = _ := by rw [← List.sum_ofFn, List.ofFn_get]
  have hω (i : Fin xs.length) := hlegal (width i) (List.get_mem xs i)
  refine ⟨⟨xs.length, width, load, ?_, ?_, hq, fun i => (hω i).1,
    fun i => (hω i).2.1, fun i => (hω i).2.2.1, fun i => (hω i).2.2.2.1,
    fun i => (hω i).2.2.2.2, ?_⟩⟩
  · simpa only [List.sum_ofFn] using congrArg List.sum hw |>.trans hx
  · exact hl'.trans hl
  · intro i
    have hi : i.val < loads.length := (Fin.cast he i).isLt
    have hj : i.val < (xs.map (FourierCap129 a b c)).length := by
      simpa only [List.length_map] using i.isLt
    have hh := hfits.get hi hj
    change loads[i.val]'hi ≤ (xs.map (FourierCap129 a b c))[i.val]'hj at hh
    change loads[i.val]'hi ≤ FourierCap129 a b c (xs[i.val]'(i.isLt))
    simpa only [List.getElem_map] using hh

variable {a b c : ℕ} (plan : FourierAllocation129 a b c)

def third : (Σ i, Fin (plan.width i)) ≃ Fin c :=
  finSigmaFinEquiv.trans (finCongr plan.width_sum)

def labels : (Σ i, Fin (plan.load i)) ≃ Fin (expected a b c) :=
  finSigmaFinEquiv.trans (finCongr plan.load_sum)

theorem third_offset (i : Fin plan.n) (k : Fin (plan.width i)) :
    (plan.third ⟨i,k⟩).val =
      (∑ j : Fin i.val, plan.width (Fin.castLE i.isLt.le j)) + k.val := by
  exact finSigmaFinEquiv_apply ⟨i,k⟩

theorem labels_offset (i : Fin plan.n) (j : Fin (plan.load i)) :
    (plan.labels ⟨i,j⟩).val =
      (∑ k : Fin i.val, plan.load (Fin.castLE i.isLt.le k)) + j.val := by
  exact finSigmaFinEquiv_apply ⟨i,j⟩

def chosen (i : Fin plan.n) : Fin (plan.load i) ↪ Fin (expected a b c) :=
  ⟨fun j => plan.labels ⟨i,j⟩, fun _ _ h =>
    Fin.ext (congrArg (fun (v : Σ k, Fin (plan.load k)) => v.2.val)
      (plan.labels.injective h))⟩

theorem cap_pos (i : Fin plan.n) : 0 < FourierCap129 a b c (plan.width i) := by
  have h := plan.quotient i
  by_contra! hn
  simp only [Nat.le_zero_eq] at hn
  rw [hn, Nat.zero_div] at h
  exact (Nat.ne_of_gt plan.qpos) h.symm

theorem cap_budget (i : Fin plan.n) :
    FourierCap129 a b c (plan.width i) * b ≤ plan.width i * deficit a b c :=
  Nat.div_mul_le_self _ _

/-- One can certify the full batch capacity even when the actual load
is smaller. The tested labels extend the chosen embedding without
moving any of its labels; no sites are duplicated. -/
theorem exists_capacity_embedding (i : Fin plan.n) :
    ∃ ext : Fin (FourierCap129 a b c (plan.width i)) ↪ Fin (expected a b c),
      ∀ j : Fin (plan.load i), ext (Fin.castLE (plan.fits i) j) = plan.chosen i j := by
  let inc := Fin.castLEEmb (plan.cap_lt i).le
  let pref := Fin.castLEEmb (plan.fits i)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (pref.trans inc) (plan.chosen i) (pref.trans inc).injective (plan.chosen i).injective
  exact ⟨inc.trans σ.toEmbedding, hσ⟩

end FourierAllocation129

#print axioms fourier_rank_expected129
#print axioms fourier_deficit_literal129
#print axioms fourier_literal_lists129
#print axioms FourierAllocation129.exists_of_strict
#print axioms FourierAllocation129.third_offset
#print axioms FourierAllocation129.labels_offset
#print axioms FourierAllocation129.cap_pos
#print axioms FourierAllocation129.cap_budget
#print axioms FourierAllocation129.exists_capacity_embedding
end RectangularH3.FortyEight.Mixed
