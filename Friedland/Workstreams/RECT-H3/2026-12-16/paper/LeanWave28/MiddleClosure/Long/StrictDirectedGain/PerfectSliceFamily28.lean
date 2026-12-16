import PerfectSlice28

namespace RectangularH3.ShortPencil.Steiner
open scoped BigOperators

theorem strict_perfect_six_family {b : ℕ} (hb : 7≤b) :
    4≤6 ∧ 6≤b ∧ b<2*b+8 ∧ 2*b+8<(6-1)*(b-1) ∧
    6*b*(2*b+8)=(4*b)*(6+b+(2*b+8)-2) := by
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rw [show 6+b+(2*b+8)-2=3*(b+4) by omega]
  ring

private theorem exists_pos_width {I : Type*} [Fintype I] {d : I → ℕ} {c : ℕ}
    (hc : 0<c) (hd : ∑ i, d i=c) : ∃ i, 0<d i := by
  by_contra! h
  have H (i : I) : d i=0 := by have := h i; omega
  simp [H] at hd
  omega

/-- The standard two-factor single-plane bound excludes any perfect
component of width one with two or more owners. -/
private theorem one_slice_no_mult_owner {L p E : ℕ} (hL : 0<L) (hp : 2≤p)
    (he : E=L*p) (h : E≤p*(L-(p-1))) : False := by
  have hh : L-(p-1)<L := by omega
  have hk := Nat.mul_lt_mul_of_pos_left hh (by omega : 0<p)
  rw [Nat.mul_comm p L,←he] at hk
  exact (not_lt_of_ge h) hk

theorem preferred_requires_large {I : Type*} [Fintype I] {b : ℕ}
    (hb : Odd b) (d p : I → ℕ) (hd : ∑ i, d i=2*b+8)
    (hp : ∑ i, p i≤4*b) (hlocal : ∀ i, (2*b)*d i≤(b+4)*p i) :
    ∃ i, b+4≤d i := by
  obtain ⟨i,hi⟩ := exists_pos_width (by omega : 0<2*b+8) hd
  exact ⟨i,Nat.le_of_dvd hi (every_preferred_component_large hb d p hd hp hlocal i)⟩

/-- With a cap of six owners in each block, the (6,2b+8,b)
orientation reduces to width one and spends four owners there.
The sharp two-factor bound forbids it. -/
theorem first_transpose_no_disjoint {I : Type*} [Fintype I] {b : ℕ} (hb : 7≤b)
    (d p : I → ℕ) (hd : ∑ i, d i=b) (hp : ∑ i, p i≤4*b)
    (hlocal : ∀ i, (8*b+48)*d i≤(2*b+12)*p i)
    (hcap : ∀ i, p i≤6)
    (hsharp : ∀ i, d i=1 → 8*b+48≤p i*((2*b+12)-(p i-1))) : False := by
  obtain ⟨i,hi⟩ := exists_pos_width (by omega : 0<b) hd
  have hperf : (8*b+48)*b=(2*b+12)*(4*b) := by ring
  have h := perfect_component_eq hperf d p hd hp hlocal i
  have hmul : (2*b+12)*(4*d i)=(2*b+12)*p i := by
    calc
      _ = (8*b+48)*d i := by ring
      _ = _ := h
  have hh := Nat.eq_of_mul_eq_mul_left (by omega : 0<2*b+12) hmul
  have hp₁ := hcap i
  have hi₁ : d i=1 := by omega
  exact one_slice_no_mult_owner (by omega) (by omega) (by rwa [hi₁,Nat.mul_one] at h)
    (hsharp i hi₁)

/-- In the (b,2b+8,6) orientation, the owner cap b likewise forces
width one. If b is not a multiple of 3 this already violates
integrality; even when it is a multiple of 3, the sharp one-slice
bound forbids the positive perfect budget. -/
theorem second_transpose_no_disjoint {I : Type*} [Fintype I] {b : ℕ} (hb : 7≤b)
    (d p : I → ℕ) (hd : ∑ i, d i=6) (hp : ∑ i, p i≤4*b)
    (hlocal : ∀ i, (2*b*(b+2))*d i≤(3*(b+2))*p i)
    (hcap : ∀ i, p i≤b)
    (hsharp : ∀ i, d i=1 → 2*b*(b+2)≤p i*((3*(b+2))-(p i-1))) : False := by
  obtain ⟨i,hi⟩ := exists_pos_width (by omega : 0<6) hd
  have hperf : (2*b*(b+2))*6=(3*(b+2))*(4*b) := by ring
  have h := perfect_component_eq hperf d p hd hp hlocal i
  have hh : (b+2)*(2*b*d i)=(b+2)*(3*p i) := by
    calc
      _ = (2*b*(b+2))*d i := by ring
      _ = (3*(b+2))*p i := h
      _ = _ := by ring
  have hc := Nat.eq_of_mul_eq_mul_left (by omega : 0<b+2) hh
  have hp₁ := hcap i
  have hi₁ : d i=1 := by
    by_contra! hh
    have htwo := Nat.mul_le_mul_left (2*b) (show 2≤d i by omega)
    omega
  have hp₂ : 2≤p i := by rw [hi₁,Nat.mul_one] at hc; omega
  exact one_slice_no_mult_owner (by omega) hp₂ (by rwa [hi₁,Nat.mul_one] at h)
    (hsharp i hi₁)

#print axioms strict_perfect_six_family
#print axioms preferred_requires_large
#print axioms first_transpose_no_disjoint
#print axioms second_transpose_no_disjoint
end RectangularH3.ShortPencil.Steiner
