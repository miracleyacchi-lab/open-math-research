import BelowTwoAllocation2253
import BelowTwoBudget2253
import ThirdPurePlanOfGroupedNext
import OuterShiftBudget2033
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem grid_below_two_symbolic2253 {h m : ℕ} (hh : 2≤h) (hm : 2*h+1≤m)
    (hu : m≤h*h+h) : GridSpan (4*h+2) (2*m) (2*m+4*h+1) ((4*h+2)*m+h) := by
  let a := 4*h+2
  let ρ := belowTwoRho2253 h hh
  let M := belowTwoM2253 h m
  let d := belowTwoClass2253 h
  let Q := belowTwoQ2253 h m hh
  let S (g : BelowTwoIx2253 h) := belowTwoPrevPair2253 h g.val
  let t (g : BelowTwoIx2253 h) := 2*m+4*h+1-(M g+M ((finRotate a).symm g))
  let special (g : BelowTwoIx2253 h) := g.val=2 ∨ g.val=3
  have hbit (i : BelowTwoIx2253 h) : belowBit2159 i.val≤1 := by unfold belowBit2159; split_ifs <;> omega
  have hM (i : BelowTwoIx2253 h) : M i=m+belowBit2159 i.val := rfl
  have hS (g : BelowTwoIx2253 h) : S g=belowBit2159 g.val+belowBit2159 ((finRotate a).symm g).val := by
    unfold S belowTwoPrevPair2253 a
    rw [below_two_prev_val2253 hh]
  have hSn (g : BelowTwoIx2253 h) : belowTwoPair2253 h ((finRotate a).symm g).val=S g := by
    unfold belowTwoPair2253
    rw [←below_two_next_val2253 hh,Equiv.apply_symm_apply,hS]
    exact Nat.add_comm _ _
  have hSle (g : BelowTwoIx2253 h) : S g≤1 :=
    hSn g ▸ below_two_pair_le_one2253 ((finRotate a).symm g).isLt
  have ht (g : BelowTwoIx2253 h) : t g=4*h+1-S g := by
    unfold t
    rw [hM,hM,hS]
    omega
  have htotal : (∑ i,M i)=a*m+h := by
    simp only [M,belowTwoM2253,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,Nat.nsmul_eq_mul,below_two_bit_total2253,a,BelowTwoIx2253]
  have hSpecialS (g : BelowTwoIx2253 h) (hg : special g) : S g=0 :=
    (below_two_prev_pair_zero2253 hh g.isLt).2 (by dsimp [special] at hg; rcases hg with hg|hg <;> simp [hg])
  have hSpecialBit (g : BelowTwoIx2253 h) (hg : special g) : belowBit2159 g.val=0 := by
    have hb := hSpecialS g hg
    rw [hS] at hb
    omega
  have hgClass (g : BelowTwoIx2253 h) : d (ρ.symm g)=1 ↔ S g=0 ∧ ¬special g := by
    let i := ρ.symm g
    have hv : belowTwoPrimary2253 h i.val=g.val := by
      rw [←below_two_primary_fin_val2253 hh]
      exact congrArg Fin.val (Equiv.apply_symm_apply ρ g)
    have hp := below_two_primary_hit2253 hh i.isLt
    rw [hv] at hp
    change (S g=0 ∧ g.val≠2 ∧ g.val≠3 ↔ belowTwoPair2253 h i.val=1) at hp
    rw [below_two_class_one2253]
    refine hp.symm.trans ⟨?_,?_⟩
    · rintro ⟨hs,h2,h3⟩
      exact ⟨hs, fun ho => ho.elim h2 h3⟩
    · rintro ⟨hs,hn⟩
      exact ⟨hs,fun ho => hn (Or.inl ho),fun ho => hn (Or.inr ho)⟩
  have hdZ (g : BelowTwoIx2253 h) (hg : special g) : d (ρ.symm g)=0 := by
    have hn : d (ρ.symm g)≠1 := fun he => ((hgClass g).1 he).2 hg
    have hh' := (d (ρ.symm g)).isLt
    apply Fin.ext
    have hn' : (d (ρ.symm g)).val≠1 := fun he => hn (Fin.ext he)
    change (d (ρ.symm g)).val=0
    omega
  have hQz0 (g : BelowTwoIx2253 h) (hg : special g) : Q 0 g=m := by
    change (if d (ρ.symm g)=0 then belowTwoBase2253 h m 0 else 0)+(if (0:Fin 2)=1 ∧ special g then h*(h+(g.val-2)) else 0)=m
    simp [hdZ g hg,belowTwoBase2253]
  have hQz1 (g : BelowTwoIx2253 h) (hg : special g) : Q 1 g=h*(h+(g.val-2)) := by
    change (if d (ρ.symm g)=1 then belowTwoBase2253 h m 1 else 0)+(if (1:Fin 2)=1 ∧ special g then h*(h+(g.val-2)) else 0)=h*(h+(g.val-2))
    simp [hdZ g hg,hg]
  have hQregular (g : BelowTwoIx2253 h) (hg : ¬special g) (j : Fin 2) : Q j g≤m := by
    change (if d (ρ.symm g)=j then (if j=1 then m-h else m) else 0) +
      (if j=1 ∧ special g then h*(h+(g.val-2)) else 0)≤m
    simp only [hg,and_false,if_false,add_zero]
    split_ifs <;> omega
  have hQpositive (g : BelowTwoIx2253 h) (hg : S g=0) : m-h≤Q 1 g := by
    by_cases hz : special g
    · rw [hQz1 g hz]
      have hprod : h*h≤h*(h+(g.val-2)) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have he := (hgClass g).2 ⟨hg,hz⟩
      change m-h≤(if d (ρ.symm g)=1 then (if (1:Fin 2)=1 then m-h else m) else 0) +
        (if (1:Fin 2)=1 ∧ special g then h*(h+(g.val-2)) else 0)
      simp [he,hz]
  let plan := purePlans98_of_grouped_next d (belowTwoAlloc2253 h m hh) M Q Fin.val
    (fun i g => i≠g ∧ finRotate a i≠g)
    (below_two_allocation_row2253 hh (by omega)) (below_two_allocation_col2253 hh)
    (below_two_allocation_chunks2253 hh hm) (below_two_allocation_legal2253 hh)
  apply grid_of_canonical_pure_physical_plan101 (by dsimp [a]; omega : 3≤a) M
    (roster_of_count102 M htotal) d Q Fin.val plan
  · intro g
    rw [hM]
    have := hbit g
    omega
  · intro g
    have hg := hSle g
    rw [hS] at hg
    rw [hM,hM]
    omega
  · intro g
    rw [hM,hM]
    omega
  · intro i
    have hi := hbit (finRotate (4*h+2) i)
    change 2*m-(m+belowBit2159 (finRotate (4*h+2) i).val)+belowTwoPair2253 h i.val=m+belowBit2159 i.val
    unfold belowTwoPair2253
    rw [←below_two_next_val2253 hh]
    omega
  · intro g j
    change 2*j.val+1≤t g
    rw [ht]
    have := hSle g
    have := j.isLt
    omega
  · intro g
    change (∑ j : Fin 2,(j.val+1)*((Q j g+t g-1)/t g))≤2*m-M g
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one,zero_add,one_mul]
    change (Q 0 g+t g-1)/t g+2*((Q 1 g+t g-1)/t g)≤2*m-M g
    by_cases hz : special g
    · rw [hM,hSpecialBit g hz,add_zero,show 2*m-m=m by omega]
      exact below_two_special_slot2253 hh hm (by rw [ht]; have := hSle g; omega)
        (by rw [hQz0 g hz])
        (by rw [hQz1 g hz]; apply Nat.mul_le_mul_left; dsimp [special] at hz; omega)
    · have hcap : m-1≤2*m-M g := by rw [hM]; have := hbit g; omega
      exact (below_regular_slot_arith_2159 (by omega) (by rw [ht]; have := hSle g; omega)
        (hQregular g hz 0) (hQregular g hz 1)).trans hcap
  · intro g
    rw [htotal,Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one, zero_mul,one_mul,zero_add]
    change ((((2*m-M g)*t g:ℕ)):ℤ)-((a*m+h-M g-M ((finRotate a).symm g):ℕ):ℤ)≤(Q 1 g:ℤ)
    have hb := below_two_signed_arith2253 hh hm (show belowBit2159 g.val+belowBit2159 ((finRotate a).symm g).val≤1 by rw [←hS]; exact hSle g)
    rw [←hS] at hb
    have hfin : (if S g=0 then ((m-h:ℕ):ℤ) else 0)≤(Q 1 g:ℤ) := by
      split_ifs with hg
      · exact_mod_cast hQpositive g hg
      · exact Int.natCast_nonneg (Q 1 g)
    have hx' : (((2*m-M g)*t g : ℕ):ℤ)-((a*m+h-M g-M ((finRotate a).symm g) : ℕ):ℤ)≤(if S g=0 then ((m-h:ℕ):ℤ) else 0) := by
      simpa only [t,hM,a] using hb
    exact hx'.trans hfin
#print axioms grid_below_two_symbolic2253
end RectangularH3.EarlyTransport46
