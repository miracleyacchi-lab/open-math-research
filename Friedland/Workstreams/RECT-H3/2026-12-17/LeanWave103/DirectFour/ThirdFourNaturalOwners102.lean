import ThirdFourCyclicLabels102
import ThirdFourAllReceiverCapacity102
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem third_four_shift_three_eq102 {a : Nat} (ha : 4≤a) (i : Fin a) :
    thirdFourShift102 i 3 = thirdRotate102 a i := by
  calc
    _ = finRotate a (thirdFourShift102 i 2) := third_four_shift_succ102 ha i 2
    _ = finRotate a (finRotate a (thirdFourShift102 i 1)) :=
      congrArg (finRotate a) (third_four_shift_succ102 ha i 1)
    _ = _ := congrArg (fun x => finRotate a (finRotate a x)) (third_four_shift_one102 ha i)

theorem third_four_shift_two_prev102 {a : Nat} (ha : 4≤a) (i : Fin a) :
    thirdFourShift102 i 2 = (finRotate a).symm (thirdRotate102 a i) := by
  apply (finRotate a).injective
  rw [Equiv.apply_symm_apply, ←third_four_shift_succ102 ha,third_four_shift_three_eq102 ha]

/-- Natural and signed budgets for the original owner word, using
the literal shift and predecessor from the checked packet route. -/
theorem third_four_natural_owners102 {a b : Nat} (ha : 4≤a) (hb : 17≤b)
    (hfour : thirdCritical101 a b = thirdFourRank101 a b) :
    let m := thirdFourM102 b
    let M := thirdFourOwner102 a b
    let R := thirdCritical101 a b
    let W (g : Fin a) := a+b+1-(M g+M ((finRotate a).symm g))
    let K (g : Fin a) := b-M g
    let N (g : Fin a) := R-M g-M ((finRotate a).symm g)
    let d (i : Fin a) := M i+M (finRotate a i)-b
    (∑ g, M g)=R ∧ (∀ g, m≤M g ∧ M g≤m+1 ∧ M g≤b) ∧
    (∀ g, a-1≤W g ∧ m-2≤K g ∧ b≤M g+M ((finRotate a).symm g)) ∧
    (∀ i, 1≤d i ∧ d i≤2 ∧ b-M (finRotate a i)+d i=M i ∧
      ((K (thirdRotate102 a i)*W (thirdRotate102 a i) : Nat) : Int) -
        (N (thirdRotate102 a i):Int) ≤ ((M i*d i : Nat) : Int)) := by
  intro m M R W K N d
  let π := finRotate a
  let ρ := thirdRotate102 a
  let h := thirdFourH102 a b
  have ha0 : 0<a := by omega
  have h₁ := third_four_word_parity102 ha hb
  obtain ⟨hm,_,hh,hpar⟩ := h₁
  change 9≤m at hm
  change h<a at hh
  have hmb : 2*m-1≤b := by
    change (b=2*m ∧ _) ∨ (b+1=2*m ∧ _) at hpar
    rcases hpar with ⟨hb',_⟩ | ⟨hb',_⟩ <;> omega
  have hword (i : Fin a) : m≤M i ∧ M i≤m+1 ∧ M i≤b := by
    have hq : h/a=0 := Nat.div_eq_of_lt hh
    have hb' := (third_four_bits_exact102 ha0 h i.val).1.2
    rw [hq] at hb'
    change m≤m+thirdFourBit102 a h i.val ∧ m+thirdFourBit102 a h i.val≤m+1 ∧
      m+thirdFourBit102 a h i.val≤b
    omega
  have hsum : (∑ g, M g)=R := by
    exact (third_four_owner_total102 ha0).trans hfour.symm
  have hp (g : Fin a) : π.symm g ≠ g := by
    intro he
    have he' := congrArg π he
    rw [π.apply_symm_apply] at he'
    have he'' := (third_four_shift_zero102 g).trans (he'.trans (third_four_shift_one102 ha g).symm)
    exact (by decide : (0:Nat)≠1) (third_four_shift_inj102 g ha0 (by omega) he'')
  have hpair (g : Fin a) : M g+M (π.symm g) ≤ R := by
    classical
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=M) (Finset.subset_univ ({g,π.symm g} : Finset (Fin a))) (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair (Ne.symm (hp g)),hsum] at h
  have hInt (i : Fin a) :
      (a:Int)-1 ≤ (a:Int)+b+1-((M (π.symm (ρ i)):Int)+M (ρ i)) ∧
      1 ≤ (M i:Int)+M (π i)-b ∧ (M i:Int)+M (π i)-b ≤ 2 ∧
      ((b:Int)-M (ρ i))*((a:Int)+b+1-((M (π.symm (ρ i)):Int)+M (ρ i)))-
        ((R:Int)-M (π.symm (ρ i))-M (ρ i)) ≤
        (M i:Int)*((M i:Int)+M (π i)-b) := by
    have H := third_four_finite_delivery102 ha hb hfour i
    dsimp only at H
    rw [third_four_shift_zero102,third_four_shift_one102 ha,third_four_shift_two_prev102 ha,
      third_four_shift_three_eq102 ha] at H
    exact ⟨H.1,H.2.2.1,H.2.2.2.1,(le_max_right 0 _).trans H.2.2.2.2.2.2.2.2⟩
  have hhead (g : Fin a) : M g+M (π.symm g)≤a+b+1 := by
    have h := (hInt (ρ.symm g)).1
    rw [ρ.apply_symm_apply] at h
    omega
  have hhead_lower (g : Fin a) : b≤M g+M (π.symm g) := by
    have h := (hInt (π.symm g)).2.1
    rw [π.apply_symm_apply] at h
    omega
  refine ⟨hsum,hword,?_,?_⟩
  · intro g
    have h := (hInt (ρ.symm g)).1
    rw [ρ.apply_symm_apply] at h
    have hmg := (hword g).2.1
    have hw : (W g : Int) = (a:Int)+b+1-((M (π.symm g):Int)+M g) := by
      change ((a+b+1-(M g+M (π.symm g)) : Nat):Int) = _
      rw [Nat.cast_sub (hhead g)]
      push_cast
      ring
    refine ⟨by omega,?_,hhead_lower g⟩
    change m-2≤b-M g
    omega
  · intro i
    obtain ⟨_,hd1,hd2,hX⟩ := hInt i
    let g := ρ i
    have hg := hhead g
    have hl : b≤M i+M (π i) := by omega
    have hMd := (hword (π i)).2.2
    have hd : (d i : Int)=(M i:Int)+M (π i)-b := by
      change ((M i+M (π i)-b : Nat):Int) = _
      rw [Nat.cast_sub hl,Nat.cast_add]
    have hk : (K g : Int) = (b:Int)-M g := by
      change ((b-M g:Nat):Int) = _
      rw [Nat.cast_sub (hword g).2.2]
    have hw : (W g : Int) = (a:Int)+b+1-((M (π.symm g):Int)+M g) := by
      change ((a+b+1-(M g+M (π.symm g)) : Nat):Int) = _
      rw [Nat.cast_sub hg]
      push_cast
      ring
    have hn : (N g : Int)=(R:Int)-M (π.symm g)-M g := by
      have hp := hpair g
      change ((R-M g-M (π.symm g):Nat):Int) = _
      rw [Nat.cast_sub (by omega : M (π.symm g)≤R-M g),
        Nat.cast_sub (by omega : M g≤R)]
      ring
    have hd' : b-M (π i)+d i=M i := by
      change b-M (π i)+(M i+M (π i)-b)=M i
      omega
    refine ⟨by omega,by omega,hd',?_⟩
    change ((K g*W g : Nat):Int)-(N g:Int) ≤ ((M i*d i : Nat):Int)
    rw [Nat.cast_mul,Nat.cast_mul,hk,hw,hn,hd]
    exact hX

#print axioms third_four_natural_owners102
end RectangularH3.EarlyTransport46

