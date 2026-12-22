import LowerOddRank0143
import LowerOddAllocation0143
import OuterShiftBudget2033
import Plateau

namespace RectangularH3.EarlyTransport46.LowerOdd0143
open scoped BigOperators Nat

theorem M_total (h m : ℕ) : (∑ i : G h,M h m i)=(2*h+1)*m+(h+1) := by
  simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,U_total,A]
  rfl

theorem prev_pair_bounds {h : ℕ} (hh : 3≤h) (g : G h) :
    1≤U g+U ((finRotate (A h)).symm g) ∧ U g+U ((finRotate (A h)).symm g)≤2 := by
  have hpair := width_pair hh ((finRotate (A h)).symm g)
  rw [Equiv.apply_symm_apply] at hpair
  have hl := (D ((finRotate (A h)).symm g)).isLt
  omega

theorem M_near_bounds {h m : ℕ} (g : G h) : m≤M h m g ∧ M h m g≤m+1 := by
  dsimp [M]
  have := U_le g
  omega

theorem hmin {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) : 5≤m := by
  have h6 : 3*2≤h*(h-1) := Nat.mul_le_mul hh (by omega)
  omega

theorem slots {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) (g : G h) :
    let t := 2*m+2*h-(M h m g+M h m ((finRotate (A h)).symm g))
    (∑ j : Fin 2, (j.val+1)*((Q m hh j g+t-1)/t))≤(2*m+1)-M h m g := by
  let t := 2*m+2*h-(M h m g+M h m ((finRotate (A h)).symm g))
  have hM : 5≤m := hmin hh hm
  have hsum := prev_pair_bounds hh g
  have ht : 2*h-2≤t := by dsimp [t,M]; omega
  have h4 : 4≤t := by omega
  have hpos : 0<t := by omega
  have hcap : m≤(2*m+1)-M h m g := by have := (M_near_bounds (m:=m) g).2;omega
  have q0 : Q m hh 0 g≤m+1 := by
    rw [q_zero hh]
    split_ifs
    · omega
    · exact (M_near_bounds _).2
  have q1 : Q m hh 1 g≤m+1 := by rw [q_one hh];exact (chunk_bounds hh hm g).1
  change (∑ j : Fin 2, (j.val+1)*((Q m hh j g+t-1)/t))≤(2*m+1)-M h m g
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,zero_add,one_mul]
  apply Nat.le_trans _ hcap
  have h0 := directFour_ceil_width102 (f:=4) (by decide) h4 q0
  have h1 := directFour_ceil_width102 (f:=4) (by decide) h4 q1
  by_cases hg : g=Ione h hh
  · have hzero : Q m hh 0 g=0 := by
      rw [q_zero hh, hg, ←rho_end hh, Equiv.symm_apply_apply,if_pos rfl]
    rw [hzero,zero_add,Nat.div_eq_of_lt (show t-1<t by omega),zero_add]
    omega
  · by_cases hp : g.val%2=0
    · have hzero : Q m hh 1 g=0 := by rw [q_one hh]; exact (chunk_bounds hh hm g).2.2 hp
      rw [hzero,zero_add,Nat.div_eq_of_lt (show t-1<t by omega),Nat.mul_zero,add_zero]
      omega
    · have hval : Q m hh 1 g=h-1 := by rw [q_one hh]; simp [chunk,hg,show g.val%2=1 by omega]
      have hd : (Q m hh 1 g+t-1)/t<2 :=
        (Nat.div_lt_iff_lt_mul hpos).2 (by rw [hval];omega)
      omega

theorem weighted {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) (g : G h) :
    (((((2*m+1)-M h m g)*(2*m+2*h-(M h m g+M h m ((finRotate (A h)).symm g)))) : ℕ) : ℤ) -
      ((((∑ i : G h,M h m i)-M h m g-M h m ((finRotate (A h)).symm g)) : ℕ) : ℤ) ≤
        ∑ j : Fin 2, (j.val*Q m hh j g : ℕ) := by
  rw [M_total,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,one_mul,zero_mul,zero_add]
  let u := U g
  let v := U ((finRotate (A h)).symm g)
  let r := (2*h+1)*m+(h+1)
  have hu : u≤1 := U_le _
  have hv : v≤1 := U_le _
  have huv : 1≤u+v := (prev_pair_bounds hh g).1
  have hm5 : 5≤m := hmin hh hm
  have hmul : 7*m≤(2*h+1)*m := Nat.mul_le_mul_right _ (by omega)
  change ((((2*m+1)-(m+u))*(2*m+2*h-((m+u)+(m+v))) : ℕ) : ℤ) -
    (((r-(m+u)-(m+v)) : ℕ) : ℤ) ≤ (Q m hh 1 g:ℤ)
  simp only [Nat.cast_mul,Nat.cast_sub (show m+u≤2*m+1 by omega),
    Nat.cast_sub (show (m+u)+(m+v)≤2*m+2*h by omega),
    Nat.cast_sub (show m+v≤r-(m+u) by dsimp [r];omega),
    Nat.cast_sub (show m+u≤r by dsimp [r];omega)]
  dsimp only [r]
  push_cast
  by_cases hU : u=0
  · have hV : v=1 := by omega
    have hp : g.val%2=1 := by
      unfold u U at hU
      split_ifs at hU; omega
    have hQ : (h-1:ℕ)≤Q m hh 1 g := by rw [q_one hh];exact (chunk_bounds hh hm g).2.1 hp
    have hQZ : (h:ℤ)-1≤(Q m hh 1 g:ℤ) := by
      rw [←Nat.cast_one,←Nat.cast_sub (show 1≤h by omega)]
      exact_mod_cast hQ
    simp only [hU,hV,Nat.cast_zero,Nat.cast_one]
    nlinarith only [hQZ]
  · have hu1 : u=1 := by omega
    have hQ : (0:ℤ)≤(Q m hh 1 g:ℤ) := by positivity
    have hhZ : (3:ℤ)≤h := by omega
    have hmZ : (5:ℤ)≤m := by omega
    rcases (show v=0 ∨ v=1 by omega) with hv0|hv1
    · simp only [hu1,hv0,Nat.cast_zero,Nat.cast_one]
      nlinarith only [hQ,hhZ,hmZ]
    · simp only [hu1,hv1,Nat.cast_one]
      nlinarith only [hQ,hhZ,hmZ]

/-- Same-original-label odd-odd lower seam. The one width-one source is
split over odd target owners; its remainder goes to the only receiver with
no width-zero load. No abstract Hall budget substitutes for real packets. -/
theorem grid_odd_even_boundary0143 {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) :
    GridSpan (2*h+1) (2*m+1) (2*m+2*h) ((2*h+1)*m+(h+1)) := by
  let plan := purePlans98_of_grouped_next D (alloc m hh) (M h m) (Q m hh) Fin.val
    (fun i g => i≠g ∧ finRotate (A h) i≠g)
    (alloc_row hh hm) (fun _ _ => rfl) (alloc_chunks hh hm (by have := hmin hh hm;omega))
    (alloc_legal hh hm)
  apply grid_of_canonical_pure_physical_plan101 (by omega : 3≤2*h+1) (M h m)
    (roster_of_count102 (M h m) (M_total h m)) D (Q m hh) Fin.val plan
  · intro g
    have := (M_near_bounds (m:=m) g).2
    omega
  · intro g
    have hg := prev_pair_bounds hh g
    change m+U g + (m+U ((finRotate (A h)).symm g)) < 2*m+2*h
    omega
  · intro g
    have hg := prev_pair_bounds hh g
    change 2*m+1 ≤ m+U g + (m+U ((finRotate (A h)).symm g))
    omega
  · intro i
    have hp := width_pair hh i
    have hU := U_le (finRotate (A h) i)
    change 2*m+1-(m+U (finRotate (A h) i))+(D i).val = m+U i
    omega
  · intro g j
    have hg := prev_pair_bounds hh g
    have hj := j.isLt
    change 2*j.val+1 ≤ 2*m+2*h-(m+U g + (m+U ((finRotate (A h)).symm g)))
    omega
  · exact slots hh hm
  · exact weighted hh hm

#print axioms slots
#print axioms weighted
#print axioms grid_odd_even_boundary0143
end RectangularH3.EarlyTransport46.LowerOdd0143
