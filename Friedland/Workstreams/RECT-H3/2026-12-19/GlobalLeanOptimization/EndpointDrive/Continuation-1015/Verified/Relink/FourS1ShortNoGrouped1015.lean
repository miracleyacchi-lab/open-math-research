import FourS1ShortGroupSlots1015
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

/-- Old grouped budget cannot cover the candidate (4,6,13):
the literal paid slots require at least ten capacity units,
whereas all four receivers have only nine. -/
theorem four_6_13_no_grouped1015 : ¬activeGroupedHit0411 4 6 13 := by
  classical
  intro hg
  change ActiveGroupedGate0411 4 6 13 (expected 4 6 13) at hg
  rw [show expected 4 6 13=15 by decide] at hg
  obtain ⟨M,n,d,A,h⟩ := hg
  have h0 := h
  obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hS,hK,hX⟩ := h0
  let T (g : Fin 4) := 13-(M g+M ((finRotate 4).symm g))
  let N (j : Fin n) (g : Fin 4) := (groupedQuota0411 d A j g+T g-1)/T g
  let Cnt (j : Fin n) := (Finset.univ.filter (fun i : Fin 4 => d i=j ∧ 0<M i)).card
  have hUpper : (∑ g : Fin 4,∑ j : Fin n,(j.val+1)*N j g)≤∑ g : Fin 4,(6-M g) := by
    exact Finset.sum_le_sum (fun g _ => hK g)
  have hLower : (∑ j : Fin n,(j.val+1)*Cnt j)≤∑ g : Fin 4,∑ j : Fin n,(j.val+1)*N j g := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [←Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (s1_short_group_slots_per_width1015 M d A h j)
  have hCnt : (∑ j : Fin n,(j.val+1)*Cnt j)=
      ∑ i : Fin 4,if 0<M i then (d i).val+1 else 0 := by
    unfold Cnt
    simp_rw [Finset.card_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : 0<M i
    · simp [hm,mul_ite]
    · simp [hm]
  have hR' := hR
  simp only [Fin.sum_univ_four] at hR'
  have hM0 := hM 0
  have hM1 := hM 1
  have hM2 := hM 2
  have hM3 := hM 3
  have hCap : (∑ g : Fin 4,(6-M g))=9 := by
    simp only [Fin.sum_univ_four]
    omega
  have hpair (i : Fin 4) : M i+M (finRotate 4 i)=6+(d i).val := by
    have hh := hclass i
    have hmi := hM (finRotate 4 i)
    omega
  have h01 := hpair 0
  have h12 := hpair 1
  have h23 := hpair 2
  have h30 := hpair 3
  rw [show finRotate 4 (0:Fin 4)=1 by decide] at h01
  rw [show finRotate 4 (1:Fin 4)=2 by decide] at h12
  rw [show finRotate 4 (2:Fin 4)=3 by decide] at h23
  rw [show finRotate 4 (3:Fin 4)=0 by decide] at h30
  have hwidth (i : Fin 4) : M i=0 ∨ (d i).val+1≤M i := by
    by_cases hz : M i=0
    · exact .inl hz
    have hExists : ∃ g, 0<A i g := by
      by_contra! hno
      have hzero (g : Fin 4) : A i g=0 := by have := hno g; omega
      have hr := hrow i
      simp [hzero] at hr
      omega
    obtain ⟨g,hg⟩ := hExists
    have hge := (hsize i g).resolve_left (by omega)
    have hsum := Finset.single_le_sum (f:=A i) (fun _ _=>Nat.zero_le _) (Finset.mem_univ g)
    rw [hrow] at hsum
    exact .inr (hge.trans hsum)
  have hw0 := hwidth 0
  have hw1 := hwidth 1
  have hw2 := hwidth 2
  have hw3 := hwidth 3
  have hOwner : 10≤∑ i : Fin 4,if 0<M i then (d i).val+1 else 0 := by
    simp only [Fin.sum_univ_four]
    split_ifs <;> omega
  rw [hCnt] at hLower
  rw [hCap] at hUpper
  omega

#print axioms four_6_13_no_grouped1015
end RectangularH3.Backwards107
