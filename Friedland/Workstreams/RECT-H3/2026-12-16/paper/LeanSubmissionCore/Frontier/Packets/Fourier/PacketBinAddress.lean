import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Basic

/-!
# G49A §1.2 without a polynomial matrix: the residue path

N is the number of used scalar cells, m the number of evaluation nodes,
and e the column height, with 0 < e ≤ m. A bin tests every column it
touches. Each occupied cell p is the pivot in bin p/m, residue p%m.
Any later cell in that equation starts its column in an earlier bin.
Such a cell can never have an earlier neighbour in its own equation.
-/
namespace RectangularH3.Packet.Bin
open Finset

variable {m e N p q : ℕ} {K : Type*} [AddCommMonoid K]

def touches (m e b q : ℕ) : Prop :=
  q/e*e < (b+1)*m ∧ b*m < (q/e+1)*e

instance (m e b q : ℕ) : Decidable (touches m e b q) := by
  unfold touches
  infer_instance

def band (N m e b : ℕ) : Finset ℕ :=
  (range N).filter (touches m e b)

def fiber (N m e p : ℕ) : Finset ℕ :=
  (band N m e (p/m)).filter (fun q => q%m=p%m)

theorem mem_fiber : q ∈ fiber N m e p ↔
    (q<N ∧ touches m e (p/m) q) ∧ q%m=p%m := by
  simp only [fiber,band,mem_filter,mem_range]

theorem own (hm : 0<m) (he : 0<e) (hp : p<N) : p ∈ fiber N m e p := by
  have h₁ := Nat.div_mul_le_self p m
  have h₂ := Nat.div_mul_le_self p e
  have h₃ := Nat.lt_div_mul_add (a:=p) hm
  have h₄ := Nat.lt_div_mul_add (a:=p) he
  refine mem_fiber.mpr ⟨⟨hp,?_⟩,rfl⟩
  unfold touches
  rw [Nat.succ_mul,Nat.succ_mul]
  exact ⟨Nat.lt_of_le_of_lt h₂ h₃,Nat.lt_of_le_of_lt h₁ h₄⟩

theorem gap (hp : p<q) (h : p%m=q%m) :
    p/m+1 ≤ q/m ∧ p+m ≤ q := by
  have ha := Nat.div_le_div_right (Nat.le_of_lt hp) (c:=m)
  have hb := Nat.mod_add_div p m
  have hc := Nat.mod_add_div q m
  have h₁ : p/m+1 ≤ q/m := by
    by_contra h'
    have heq : q/m=p/m := by omega
    rw [heq] at hc
    omega
  have hd := Nat.mul_le_mul_left m h₁
  rw [Nat.mul_succ] at hd
  exact ⟨h₁,by omega⟩

theorem no_return {r : ℕ} (he : 0<e) (hle : e≤m) (hpq : p<q)
    (hq : q ∈ fiber N m e p) (hr : r ∈ fiber N m e q) (hrq : r<q) : False := by
  obtain ⟨⟨_,h₁,_⟩,h₂⟩ := mem_fiber.mp hq
  obtain ⟨⟨_,_,h₃⟩,h₄⟩ := mem_fiber.mp hr
  have h₅ := Nat.mul_le_mul_right m (gap hpq h₂.symm).1
  have h₆ := (gap hrq h₄).2
  have h₇ : r/e+1 ≤ q/e := by
    apply (Nat.le_div_iff_mul_le he).mpr
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self r e
    omega
  have h₈ := Nat.mul_le_mul_right e h₇
  omega

theorem path_zero (hm : 0<m) (he : 0<e) (hle : e≤m)
    (X : ℕ → K) (h : ∀ p<N, ∑ q ∈ fiber N m e p, X q = 0) {p : ℕ} (hp : p<N)
    (hback : ∀ q ∈ fiber N m e p, q<p → X q = 0) : X p = 0 := by
  have hx := h p hp
  rw [Finset.sum_eq_single_of_mem p (own hm he hp)] at hx
  · exact hx
  intro q hq hne
  rcases lt_or_gt_of_ne hne with hq'|hq'
  · exact hback q hq hq'
  have hn := (mem_fiber.mp hq).1.1
  exact path_zero hm he hle X h hn
    (fun _ hr hrq => False.elim (no_return he hle hq' hq hr hrq))
termination_by N-p
decreasing_by omega

theorem eliminate (hm : 0<m) (he : 0<e) (hle : e≤m)
    (X : ℕ → K) (h : ∀ p<N, ∑ q ∈ fiber N m e p, X q = 0) (hp : p<N) :
    X p = 0 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    exact path_zero hm he hle X h hp (fun q hq h' => ih q h' (mem_fiber.mp hq).1.1)

#print axioms no_return
#print axioms eliminate
end RectangularH3.Packet.Bin
