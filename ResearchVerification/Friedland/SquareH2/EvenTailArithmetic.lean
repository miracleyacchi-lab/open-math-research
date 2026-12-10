import ResearchVerification.Friedland.SquareGroupedArithmetic

/-! Explicit arithmetic for the size-two even tail of the existing
even-grouped-closure proof (D). All counts use the original critical rank.
The independent tail bounds make the nonlinear calculation reusable. -/

namespace ResearchVerification.Friedland.SquareH2.EvenTailArithmetic

open SquareWidthAnchors
open scoped Nat BigOperators

def pairs (d i : ℕ) : ℕ := i*(d*d-1)
def marks (d n i : ℕ) : ℕ := n + if i=d then 1 else 0
def out (d i : ℕ) : ℕ := if i<d then 2*pairs d (i+1) else 0

structure Bounds (d n : ℕ) : Prop where
  axis : 3 ≤ d
  pack : 2*d*(d*d-1)+4*d+10 ≤ n
  correction : (d+1)*d*d ≤ n
  carrier : (d+2)^2 ≤ n

theorem bounds_of_paper (d n : ℕ) (hd : 3 ≤ d)
    (hm : 4*d^3+4*d^2+4*d+10 ≤ n+d) : Bounds d n := by
  have hd2 : d ≤ d*d := by
    have H := Nat.mul_le_mul_right d (show 1 ≤ d by omega)
    simpa only [one_mul] using H
  have hp := Nat.mul_le_mul_left (2*d) (Nat.sub_le (d*d) 1)
  have hsq : 0 ≤ d^2 := Nat.zero_le _
  have hcub : 0 ≤ d^3 := Nat.zero_le _
  refine ⟨hd,?_,?_,?_⟩
  · nlinarith only [hm,hp,hd2,hsq,hcub]
  · nlinarith only [hm,hsq,hcub]
  · nlinarith only [hm,hd2,hsq,hcub]

theorem expected_eq (d n : ℕ) (h : Bounds d n) :
    expected (2*(d+1)) (n+d)=(d+1)*n+1 := by
  unfold expected
  have hden : 2*(d+1)+(n+d)+(n+d)-2=2*(n+2*d) := by omega
  rw [hden]
  let D := 2*(n+2*d)
  let C := (d+1)*n
  change (2*(d+1)*(n+d)*(n+d)) ⌈/⌉ D=C+1
  have hp : 0<D := by dsimp [D]; have H := h.axis; omega
  have hI : 2*(d+1)*(n+d)*(n+d)=D*C+2*((d+1)*d*d) := by
    dsimp [D,C]
    ring
  have hc : 2*((d+1)*d*d) ≤ D := by
    dsimp [D]
    have H := h.correction
    omega
  have hc0 : 0<2*((d+1)*d*d) := by
    have hd : 0<d := by have H := h.axis; omega
    positivity
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hp).mpr
    rw [hI,Nat.mul_add,mul_one]
    omega
  · by_contra! hb
    have hh : (2*(d+1)*(n+d)*(n+d)) ⌈/⌉ D ≤ C := by omega
    have H := (ceilDiv_le_iff_le_mul hp).mp hh
    rw [hI] at H
    omega

theorem marks_bounds (d n i : ℕ) : n ≤ marks d n i ∧ marks d n i ≤ n+1 := by
  unfold marks
  split <;> omega

theorem pairs_bound (d i : ℕ) (hi : i ≤ d) :
    2*pairs d i ≤ 2*d*(d*d-1) := by
  unfold pairs
  have H := Nat.mul_le_mul_right (d*d-1) hi
  calc
    2*(i*(d*d-1)) ≤ 2*(d*(d*d-1)) := Nat.mul_le_mul_left 2 H
    _ = _ := by ring

theorem out_bound (d i : ℕ) : out d i ≤ 2*d*(d*d-1) := by
  unfold out
  split
  · rename_i hi
    exact pairs_bound d (i+1) (by omega)
  · omega

theorem enough_marks (d n i : ℕ) (h : Bounds d n) (hi : i ≤ d) :
    2*pairs d i ≤ marks d n i := by
  have hp := pairs_bound d i hi
  have hN := h.pack
  have hk := (marks_bounds d n i).1
  omega

/-- Exact unused radial budget, deliberately bounded more strongly
than the H=2 closed structured gate requires. -/
theorem budget (d n i : ℕ) (h : Bounds d n) :
    let m := n+d
    let k := marks d n i
    let B := out d i
    let E := expected (2*(d+1)) m-B-k
    k ≤ m ∧ B ≤ m ∧ 5 ≤ k ∧ 1 ≤ m-k ∧ m-k ≤ d ∧
      2*(m+d) ≤ E ∧ (m-k+2)^2-2 ≤ E := by
  dsimp only
  have hd := h.axis
  have hn := h.pack
  have hC := h.carrier
  obtain ⟨hkl,hku⟩ := marks_bounds d n i
  have hB := out_bound d i
  have h3 : 3*n ≤ d*n := Nat.mul_le_mul_right n hd
  have hR : (d+1)*n+1=d*n+n+1 := by ring
  have hE : 2*(n+d+d) ≤ expected (2*(d+1)) (n+d)-out d i-marks d n i := by
    rw [expected_eq d n h,hR]
    omega
  have hu : n+d-marks d n i ≤ d := by omega
  have hpow : (n+d-marks d n i+2)^2 ≤ (d+2)^2 := by
    rw [pow_two,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨by omega,by omega,by omega,by omega,hu,hE,by omega⟩

theorem variance (d n : ℕ) (h : Bounds d n) :
    (n+d)*(n+d)-expected (2*(d+1)) (n+d)=
      n*(n+d-1)+(d*d-1) := by
  rw [expected_eq d n h]
  have hd := h.axis
  have hd2 : 1 ≤ d*d := by
    have H := Nat.mul_pos (by omega : 0<d) (by omega : 0<d)
    omega
  have hD : d*d-1+1=d*d := by omega
  have hN : n*(n+d-1)+n=n*(n+d) := by
    calc
      n*(n+d-1)+n=n*(n+d-1)+n*1 := by rw [mul_one]
      _ = n*(n+d-1+1) := (Nat.mul_add _ _ _).symm
      _ = n*(n+d) := by rw [show n+d-1+1=n+d by omega]
  have H : (n+d)*(n+d)=(d+1)*n+1+n*(n+d-1)+(d*d-1) := by
    nlinarith only [hD,hN]
  omega

/-- Nonterminal blocks have equality; the last block absorbs precisely
the ceiling slack. This is the actual incoming/outgoing carry bound. -/
theorem carry (d n i : ℕ) (h : Bounds d n) (hi : i ≤ d) :
    2*((n+d)*(n+d)-expected (2*(d+1)) (n+d))+2*pairs d i ≤
      marks d n i*(2*(n+d)-2)+out d i := by
  rw [variance d n h]
  have hd := h.axis
  have hL : 2*(n+d)-2=2*(n+d-1) := by omega
  rw [hL]
  by_cases hi' : i<d
  · simp only [marks,if_neg (ne_of_lt hi'),add_zero,out,if_pos hi',pairs]
    ring_nf
    omega
  · have he : i=d := by omega
    subst i
    simp only [marks,if_pos rfl,out,lt_irrefl,if_false,add_zero,pairs]
    have hc := h.correction
    have ht : (d+1)*(d*d-1) ≤ n+d-1 := calc
      (d+1)*(d*d-1) ≤ (d+1)*(d*d) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (d+1)*d*d := by ring
      _ ≤ n := hc
      _ ≤ n+d-1 := by omega
    have H := Nat.mul_le_mul_left 2 ht
    calc
      _ = 2*n*(n+d-1)+2*((d+1)*(d*d-1)) := by ring
      _ ≤ 2*n*(n+d-1)+2*(n+d-1) := Nat.add_le_add_left H _
      _ = _ := by ring

theorem sum_marks (d n : ℕ) :
    (∑ i : Fin (d+1),marks d n i.val)=(d+1)*n+1 := by
  classical
  let last : Fin (d+1) := ⟨d,by omega⟩
  have hs (i : Fin (d+1)) : marks d n i.val=n+(if i=last then 1 else 0) := by
    unfold marks
    have h : i.val=d ↔ i=last := by
      constructor
      · intro H
        exact Fin.ext H
      · intro H
        exact congrArg Fin.val H
    by_cases hi : i=last
    · have hval : i.val=d := h.mpr hi
      simp [hi,hval]
    · have hval : i.val≠d := fun H => hi (h.mp H)
      simp [hi,hval]
  simp_rw [hs]
  simp [Finset.sum_add_distrib]

#print axioms bounds_of_paper
#print axioms expected_eq
#print axioms enough_marks
#print axioms budget
#print axioms carry
#print axioms sum_marks

end ResearchVerification.Friedland.SquareH2.EvenTailArithmetic
