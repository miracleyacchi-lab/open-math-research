import EarlyGroupedGate0411
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

theorem grouped_band91_slot_bound0411 {n : ℕ} {M : Fin 13 → ℕ}
    {d : Fin 13 → Fin n} {A : Fin 13 → Fin 13 → ℕ}
    (h : GroupedBudget0411 13 91 134 M d A) (g : Fin 13) (j : Fin n) :
    let t := 91-(M g+M ((finRotate 13).symm g))
    (j.val+1)*((groupedQuota0411 d A j g+t-1)/t)≤13-M g := by
  obtain ⟨hr,hrow,hsizes,hlegal,hM,hct,hfull,hclass,hsize,hK,hX⟩:=h
  let t := 91-(M g+M ((finRotate 13).symm g))
  change (j.val+1)*((groupedQuota0411 d A j g+t-1)/t)≤13-M g
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hK g)

theorem grouped_band91_edge_width0411 {n : ℕ} {M : Fin 13 → ℕ}
    {d : Fin 13 → Fin n} {A : Fin 13 → Fin 13 → ℕ}
    (h : GroupedBudget0411 13 91 134 M d A) {i g : Fin 13} (hA : 0<A i g) :
    (d i).val+1 ≤ 13-M g := by
  have hq : A i g ≤ groupedQuota0411 d A (d i) g := by
    unfold groupedQuota0411
    calc
      A i g = (if d i=d i then A i g else 0) := by simp
      _ ≤ _ := Finset.single_le_sum (f:=fun k : Fin 13=>if d k=d i then A k g else 0)
          (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have hs := grouped_band91_slot_bound0411 h g (d i)
  obtain ⟨hr,hrow,hsizes,hlegal,hM,hct,hfull,hclass,hsize,hK,hX⟩:=h
  let t := 91-(M g+M ((finRotate 13).symm g))
  have ht : 0<t := Nat.sub_pos_of_lt (hct g)
  have hceil : 1 ≤ (groupedQuota0411 d A (d i) g+t-1)/t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    omega
  calc
    _ = ((d i).val+1)*1 := by simp
    _ ≤ ((d i).val+1)*((groupedQuota0411 d A (d i) g+t-1)/t) := Nat.mul_le_mul_left _ hceil
    _ ≤ _ := hs

theorem grouped_band91_receive0411 {n : ℕ} {M : Fin 13 → ℕ}
    {d : Fin 13 → Fin n} {A : Fin 13 → Fin 13 → ℕ}
    (h : GroupedBudget0411 13 91 134 M d A) {i : Fin 13} (hpos : 0<M i) :
    ∃ g : Fin 13, (d i).val+1 ≤ 13-M g := by
  have hcopy:=h
  obtain ⟨hr,hrow,hsizes,hlegal,hM,hct,hfull,hclass,hsize,hK,hX⟩:=hcopy
  by_contra! hno
  have hz (g : Fin 13) : A i g=0 := by
    by_contra hh
    have hp : 0<A i g := Nat.pos_of_ne_zero hh
    exact (not_le_of_gt (hno g)) (grouped_band91_edge_width0411 h hp)
  have hEq := hrow i
  simp only [hz,Finset.sum_const_zero] at hEq
  omega

#print axioms grouped_band91_slot_bound0411
#print axioms grouped_band91_edge_width0411
#print axioms grouped_band91_receive0411
end RectangularH3.Backwards107
