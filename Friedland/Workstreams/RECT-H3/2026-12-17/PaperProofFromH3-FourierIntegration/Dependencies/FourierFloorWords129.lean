import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

namespace RectangularH3.Fourier129

open scoped Nat BigOperators

def floorWord (m n j : ℕ) : ℕ :=
  ((j+1)*n ⌈/⌉ m) - (j*n ⌈/⌉ m)

private lemma ceil_mono129 {m x y : ℕ} (hm : 0<m) (h : x≤y) :
    x ⌈/⌉ m ≤ y ⌈/⌉ m :=
  (ceilDiv_le_iff_le_mul hm).2 (h.trans ((ceilDiv_le_iff_le_mul hm).1 le_rfl))

private lemma ceil_add129 {m x y : ℕ} (hm : 0<m) :
    (x+y) ⌈/⌉ m ≤ (x ⌈/⌉ m)+(y ⌈/⌉ m) := by
  apply (ceilDiv_le_iff_le_mul hm).2
  rw [Nat.mul_add]
  exact Nat.add_le_add ((ceilDiv_le_iff_le_mul hm).1 le_rfl)
    ((ceilDiv_le_iff_le_mul hm).1 le_rfl)

theorem floorWord_le_one {m n j : ℕ} (hm : 0<m) (hn : n≤m) :
    floorWord m n j ≤ 1 := by
  have hc : n ⌈/⌉ m ≤ 1 := (ceilDiv_le_iff_le_mul hm).2 (by simpa using hn)
  have h := ceil_add129 (x:=j*n) (y:=n) hm
  unfold floorWord
  rw [Nat.add_one_mul]
  omega

theorem floorWord_window_eq {m n : ℕ} (hm : 0<m) (j N : ℕ) :
    (∑ r ∈ Finset.range N, floorWord m n (j+r)) =
      ((j+N)*n ⌈/⌉ m) - (j*n ⌈/⌉ m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold floorWord
    have h1 := ceil_mono129 (m:=m) hm
      (Nat.mul_le_mul_right n (Nat.le_add_right j N))
    have h2 := ceil_mono129 (m:=m) hm
      (Nat.mul_le_mul_right n (show j+N≤j+N+1 by omega))
    simp only [← Nat.add_assoc] at *
    omega

theorem floorWord_window {m n : ℕ} (hm : 0<m) (j N : ℕ) :
    (∑ r ∈ Finset.range N, floorWord m n (j+r)) ≤ N*n ⌈/⌉ m := by
  rw [floorWord_window_eq hm j N,Nat.add_mul]
  have ha := ceil_add129 (x:=j*n) (y:=N*n) hm
  omega

/-- The ceiling-difference word really measures visits to the set
of floor values, not some unconnected numerical condition. -/
theorem floorWord_visit_iff {m n j : ℕ} (hm : 0<m) (hn : 0<n) :
    floorWord m n j ≠ 0 ↔ ∃ k : ℕ, k*m/n=j := by
  have hlow : ∀ k, j ≤ k*m/n ↔ j*n ⌈/⌉ m ≤ k := by
    intro k
    rw [Nat.le_div_iff_mul_le hn,ceilDiv_le_iff_le_mul hm,Nat.mul_comm m k]
  have hhigh : ∀ k, k*m/n < j+1 ↔ k < (j+1)*n ⌈/⌉ m := by
    intro k
    constructor
    · intro h
      by_contra! hc
      exact (not_le_of_gt h)
        ((Nat.le_div_iff_mul_le hn).2 (by
          have := (ceilDiv_le_iff_le_mul hm).1 hc
          rwa [Nat.mul_comm m k] at this))
    · intro h
      by_contra! hc
      exact (not_le_of_gt h)
        ((ceilDiv_le_iff_le_mul hm).2 (by
          have := (Nat.le_div_iff_mul_le hn).1 hc
          rwa [Nat.mul_comm m k]))
  constructor
  · intro h
    let k := j*n ⌈/⌉ m
    refine ⟨k,?_⟩
    have hl := (hlow k).2 le_rfl
    have hh := (hhigh k).2 (by unfold floorWord at h; dsimp only [k]; omega)
    omega
  · rintro ⟨k,hk⟩
    have hl : j*n ⌈/⌉ m ≤ k := (hlow k).1 (by omega)
    have hh : k < (j+1)*n ⌈/⌉ m := (hhigh k).1 (by omega)
    unfold floorWord
    omega

private lemma ceil_period129 {m x q : ℕ} (hm : 0<m) :
    (x+m*q) ⌈/⌉ m = (x ⌈/⌉ m)+q := by
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hm).2
    rw [Nat.mul_add]
    exact Nat.add_le_add_right ((ceilDiv_le_iff_le_mul hm).1 le_rfl) _
  · by_contra! hn
    have hq : q ≤ (x+m*q) ⌈/⌉ m := by
      by_contra! h
      have h' : m*((x+m*q) ⌈/⌉ m) < m*q := Nat.mul_lt_mul_of_pos_left h hm
      have hh : x+m*q ≤ m*((x+m*q) ⌈/⌉ m) :=
        (ceilDiv_le_iff_le_mul hm).1 le_rfl
      omega
    let v := (x+m*q) ⌈/⌉ m
    have he : v-q+q=v := Nat.sub_add_cancel hq
    have hv : x+m*q ≤ m*v := (ceilDiv_le_iff_le_mul hm).1 le_rfl
    have hm' : m*v = m*(v-q)+m*q := by rw [← Nat.mul_add,he]
    have hx : x ⌈/⌉ m ≤ v-q := (ceilDiv_le_iff_le_mul hm).2 (by omega)
    change v < (x ⌈/⌉ m)+q at hn
    omega

theorem floorWord_periodic {m n : ℕ} (hm : 0<m) (j : ℕ) :
    floorWord m n (j+m) = floorWord m n j := by
  unfold floorWord
  rw [show (j+m+1)*n=(j+1)*n+m*n by ring,
    Nat.add_mul j m n,ceil_period129 hm,ceil_period129 hm]
  omega

/-- The literal first period, using only the n selected floors. -/
theorem floorWord_first_period {m n j : ℕ} (hm : 0<m) (hj : j<m) :
    floorWord m n j ≠ 0 ↔
      ∃ k : ℕ, k<n ∧ k*m/n=j := by
  by_cases hn : n=0
  · subst n
    simp [floorWord]
  have hn' : 0<n := by omega
  rw [floorWord_visit_iff hm hn']
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_,hk⟩
    have hl : k*m/n<m := by rw [hk]; exact hj
    have hs := (Nat.div_lt_iff_lt_mul hn').1 hl
    by_contra! h
    have h' := Nat.mul_le_mul_right m h
    rw [Nat.mul_comm n m] at h'
    omega
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩

private lemma ceil_strict_pred129 {m x : ℕ} (hm : 0<m) (h : 0<(x ⌈/⌉ m)) :
    m*((x ⌈/⌉ m)-1)<x := by
  by_contra! h'
  have := (ceilDiv_le_iff_le_mul hm).2 h'
  omega

/-- Integer form of s/e + d/b ≤ 1 implies the sum of the two window
ceiling bounds is at most N+1. -/
theorem ceil_window_pair129 {e b s d : ℕ} (he : 0<e) (hb : 0<b)
    (hs : s≤e) (hd : d≤b) (hdensity : s*b+d*e≤e*b) (N : ℕ) :
    (N*s ⌈/⌉ e)+(N*d ⌈/⌉ b)≤N+1 := by
  let u := N*s ⌈/⌉ e
  let v := N*d ⌈/⌉ b
  change u+v≤N+1
  have hu : u≤N := (ceilDiv_le_iff_le_mul he).2
    (by simpa [Nat.mul_comm e N] using Nat.mul_le_mul_left N hs)
  have hv : v≤N := (ceilDiv_le_iff_le_mul hb).2
    (by simpa [Nat.mul_comm b N] using Nat.mul_le_mul_left N hd)
  by_cases h0 : u=0
  · omega
  by_cases h1 : v=0
  · omega
  have hx : b*(e*(u-1)) < b*(N*s) :=
    Nat.mul_lt_mul_of_pos_left (ceil_strict_pred129 he (by omega : 0<u)) hb
  have hy : e*(b*(v-1)) < e*(N*d) :=
    Nat.mul_lt_mul_of_pos_left (ceil_strict_pred129 hb (by omega : 0<v)) he
  have hz := (Nat.add_lt_add hx hy).trans_le (show
      b*(N*s)+e*(N*d)≤(e*b)*N by
    calc
      _ = N*(s*b+d*e) := by ring
      _ ≤ N*(e*b) := Nat.mul_le_mul_left N hdensity
      _ = _ := Nat.mul_comm _ _)
  have hrew : b*(e*(u-1))+e*(b*(v-1))=(e*b)*((u-1)+(v-1)) := by ring
  rw [hrew] at hz
  have him := Nat.lt_of_mul_lt_mul_left hz
  omega

#print axioms floorWord_window
#print axioms floorWord_first_period
#print axioms floorWord_periodic
#print axioms ceil_window_pair129
end RectangularH3.Fourier129
