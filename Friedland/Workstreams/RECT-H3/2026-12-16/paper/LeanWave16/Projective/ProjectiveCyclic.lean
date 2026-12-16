import ProjectiveShared
import Mathlib.Order.Interval.Finset.Nat

/-! A bounded cyclic visit allocation with all quotas met. No Hall
hypothesis on a hidden graph: each column receives a consecutive interval
of occurrences in the repeated word, of length at most its period. -/
namespace RectangularH3.Projective
noncomputable section

def start {n : ℕ} (p : Fin n → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if h : i < n then p ⟨i,h⟩ else 0

theorem prefix_succ {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    start p (j+1) = start p j + p j := by
  simp [start,Finset.sum_range_succ,j.isLt]

theorem prefix_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (start p) := by
  intro j k h
  apply Finset.sum_le_sum_of_subset
  exact Finset.range_subset_range.mpr h

theorem prefix_all {n : ℕ} (p : Fin n → ℕ) : start p n = ∑ j, p j :=
  (Finset.sum_fin_eq_sum_range p).symm

/-- Every position before the total has an owner and a position in its
consecutive allocated block. Empty blocks are harmless. -/
theorem belongs {n : ℕ} (p : Fin n → ℕ) (s : ℕ) (hs : s < ∑ j,p j) :
    ∃ j : Fin n, ∃ k : Fin (p j), start p j + k = s := by
  have h : ∃ i, s < start p i := ⟨n,prefix_all p ▸ hs⟩
  let m := Nat.find h
  have hm : s < start p m := Nat.find_spec h
  have hm0 : 0 < m := by
    by_contra! hz
    have : m = 0 := by omega
    rw [this] at hm
    simp [start] at hm
  have hmn : m ≤ n := Nat.find_min' h (prefix_all p ▸ hs)
  let j : Fin n := ⟨m-1,by omega⟩
  have he : j.val+1=m := by dsimp [j]; omega
  have hlo : start p j ≤ s := Nat.le_of_not_gt (Nat.find_min h (by dsimp [j,m]; omega))
  have hup : s < start p j + p j := by rw [← prefix_succ,he]; exact hm
  exact ⟨j,⟨s-start p j,by omega⟩,by simp; omega⟩

theorem mod_inj_of_interval {m a b c d : ℕ}
    (ha : a ≤ c) (hb : a ≤ d) (hc : c < a+b) (hd : d < a+b)
    (hbm : b ≤ m) (h : c % m = d % m) : c = d := by
  have cdiv := Nat.mod_add_div c m
  have ddiv := Nat.mod_add_div d m
  rcases lt_trichotomy (c/m) (d/m) with hlt|he|hgt
  · have hl := Nat.mul_le_mul_left m (show c/m+1 ≤ d/m by omega)
    rw [Nat.mul_add,Nat.mul_one] at hl
    omega
  · rw [he,h] at cdiv
    omega
  · have hl := Nat.mul_le_mul_left m (show d/m+1 ≤ c/m by omega)
    rw [Nat.mul_add,Nat.mul_one] at hl
    omega

/-- The coordinates omitted by a particular input column. -/
def omitCodes {n m : ℕ} (p : Fin n → ℕ) (hm : 0 < m) (hp : ∀ j, p j ≤ m)
    (j : Fin n) : Fin (p j) ↪ Fin m :=
  ⟨fun s => ⟨(start p j + s) % m,Nat.mod_lt _ hm⟩, fun s t h => by
    apply Fin.ext
    have h' := congrArg Fin.val h
    change (start p j + s) % m = (start p j + t) % m at h'
    have he := mod_inj_of_interval (by omega) (by omega)
      (Nat.add_lt_add_left s.isLt _) (Nat.add_lt_add_left t.isLt _) (hp j) h'
    omega⟩

/-- At least r different input columns visit every label, even with
unequal quotas and empty columns. -/
theorem cyclic_visits {n m r : ℕ} (p : Fin n → ℕ) (hm : 0 < m)
    (hp : ∀ j, p j ≤ m) (hr : m*r ≤ ∑ j, p j) :
    ∃ e : Fin m → Fin r ↪ Fin n,
      ∀ x v, ∃ k : Fin (p (e x v)), omitCodes p hm hp (e x v) k = x := by
  have step (x : Fin m) (v : Fin r) : m*v+x < ∑ j,p j := by
    have h := Nat.mul_le_mul_left m (show v.val+1 ≤ r by exact v.isLt)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  choose j k hj using fun (x : Fin m) (v : Fin r) => belongs p (m*v+x) (step x v)
  have hmod (x : Fin m) (v : Fin r) : omitCodes p hm hp (j x v) (k x v) = x := by
    apply Fin.ext
    change (start p (j x v) + (k x v).val) % m = x
    rw [hj,Nat.mul_add_mod,Nat.mod_eq_of_lt x.isLt]
  refine ⟨fun x => ⟨j x,?_⟩,fun x v => ⟨k x v,hmod x v⟩⟩
  intro v v' h
  apply Fin.ext
  have he : m*v.val+x.val = m*v'.val+x.val := by
    have hov (i : Fin r) : start p (j x i) ≤ m*i.val+x.val ∧
        m*i.val+x.val < start p (j x i) + p (j x i) := by
      rw [← hj x i]
      exact ⟨by omega,Nat.add_lt_add_left (k x i).isLt _⟩
    obtain ⟨hva,hvb⟩ := hov v
    obtain ⟨hva',hvb'⟩ := hov v'
    rw [← h] at hva' hvb'
    apply mod_inj_of_interval hva hva' hvb hvb' (hp _)
    rw [Nat.mul_add_mod,Nat.mul_add_mod]
  have hm' : m*v.val = m*v'.val := by omega
  exact Nat.eq_of_mul_eq_mul_left hm hm'

#print axioms cyclic_visits
end
end RectangularH3.Projective
