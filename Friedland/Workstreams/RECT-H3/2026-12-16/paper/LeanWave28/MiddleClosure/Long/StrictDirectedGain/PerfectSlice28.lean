import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! Arithmetic rigidity of every disjoint slice assembly, not just a
particular owner-pencil construction. It does not forbid joins which share
or transfer actual tangent directions. -/
namespace RectangularH3.ShortPencil.Steiner

open scoped BigOperators

theorem perfect_component_eq {I : Type*} [Fintype I] {L E r c : ℕ}
    (hperfect : E*c=L*r) (d p : I → ℕ) (hd : ∑ i, d i=c)
    (hp : ∑ i, p i≤r) (hlocal : ∀ i, E*d i≤L*p i) : ∀ i, E*d i=L*p i := by
  classical
  have hm : (∑ i, L*p i) ≤ (∑ i, E*d i) := by
    rw [←Finset.mul_sum,←Finset.mul_sum,hd,hperfect]
    exact Nat.mul_le_mul_left _ hp
  intro i
  apply le_antisymm (hlocal i)
  by_contra! h
  exact (not_lt_of_ge hm) (Finset.sum_lt_sum
    (fun i _ => hlocal i) ⟨i,Finset.mem_univ i,h⟩)

theorem perfect_component_denominator {I : Type*} [Fintype I] {L E r c Q n : ℕ}
    (hperfect : E*c=L*r) (hL : 0<L) (hred : E*Q=L*n) (hc : Q.Coprime n)
    (d p : I → ℕ) (hd : ∑ i, d i=c) (hp : ∑ i, p i≤r)
    (hlocal : ∀ i, E*d i≤L*p i) : ∀ i, Q ∣ d i := by
  intro i
  have hi := perfect_component_eq hperfect d p hd hp hlocal i
  have heq : L*(n*d i)=L*(Q*p i) := by
    calc
      _ = (L*n)*d i := by rw [Nat.mul_assoc]
      _ = Q*(E*d i) := by rw [←hred,Nat.mul_comm E Q,Nat.mul_assoc]
      _ = _ := by rw [hi,Nat.mul_left_comm]
  have h := Nat.eq_of_mul_eq_mul_left hL heq
  exact hc.dvd_of_dvd_mul_left ⟨p i,h⟩

/-- The perfect family (6,b,2b+8) has critical rank 4b, E=2b,
L=b+4 and no nonempty disjoint component of width below b+4 when b
is odd. In particular, every bounded-width disjoint method fails on
arbitrarily large admissible formats, regardless of its local geometry. -/
theorem every_preferred_component_large {I : Type*} [Fintype I] {b : ℕ}
    (hb : Odd b) (d p : I → ℕ) (hd : ∑ i, d i=2*b+8)
    (hp : ∑ i, p i≤4*b) (hlocal : ∀ i, (2*b)*d i≤(b+4)*p i) :
    ∀ i, b+4 ∣ d i := by
  have hperf : 2*b*(2*b+8)=(b+4)*(4*b) := by ring
  have hb₄ : Odd (b+4) := by
    obtain ⟨k,hk⟩ := hb
    exact ⟨k+2,by omega⟩
  have hq₂ : (b+4).Coprime 2 := hb₄.coprime_two_right
  have hq₈ : (b+4).Coprime 8 := by simpa using hq₂.pow_right 3
  intro i
  have hi := perfect_component_eq hperf d p hd hp hlocal i
  have he : (b+4)*(2*d i)=(b+4)*p i+8*d i := by
    calc
      _ = (2*b)*d i+8*d i := by ring
      _ = _ := by rw [hi]
  have hx : b+4∣ (b+4)*p i+8*d i := ⟨2*d i,he.symm⟩
  exact hq₈.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hx)

#print axioms perfect_component_denominator
#print axioms every_preferred_component_large
end RectangularH3.ShortPencil.Steiner
