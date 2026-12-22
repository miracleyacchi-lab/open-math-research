import BelowQAllocation2159
import BelowQBudgetArithmetic2159
import ThirdPurePlanOfGroupedNext
import OuterShiftBudget2033
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem grid_below_q_symbolic_2159 {h m : ℕ} (hh : 2≤h) (hm : 2*h+1≤m)
    (hu : m≤2*h*h+2*h) : GridSpan (4*h+1) (2*m) (2*m+4*h) ((4*h+1)*m+h) := by
  let a := 4*h+1
  let z := belowSpecial2159 h hh
  let ρ := belowRho2159 h hh
  let M := belowM2159 h m
  let d := belowClass2159 h
  let Q := belowQ2159 h m hh
  let S (g : BelowIx2159 h) := belowPrevPair2159 h g.val
  let t (g : BelowIx2159 h) := 2*m+4*h-(M g+M ((finRotate a).symm g))
  have hbit (i : BelowIx2159 h) : belowBit2159 i.val≤1 := by unfold belowBit2159; split_ifs <;> omega
  have hM (i : BelowIx2159 h) : M i=m+belowBit2159 i.val := rfl
  have hS (g : BelowIx2159 h) : S g=belowBit2159 g.val+belowBit2159 ((finRotate a).symm g).val := by
    unfold S belowPrevPair2159 a
    rw [below_prev_val_2159 hh]
  have hSn (g : BelowIx2159 h) : belowPair2159 h ((finRotate a).symm g).val=S g := by
    unfold belowPair2159
    rw [←below_next_val_2159 hh,Equiv.apply_symm_apply,hS]
    exact Nat.add_comm _ _
  have hSle (g : BelowIx2159 h) : S g≤1 :=
    hSn g ▸ below_pair_le_one_2159 ((finRotate a).symm g).isLt
  have ht (g : BelowIx2159 h) : t g=4*h-S g := by
    unfold t
    rw [hM,hM,hS]
    omega
  have htotal : (∑ i,M i)=a*m+h := by
    simp only [M,belowM2159,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,Nat.nsmul_eq_mul,below_bit_total_2159,a,BelowIx2159]
  have hzS : S z=0 := by
    change belowPrevPair2159 h 2=0
    exact (below_prev_pair_zero_2159 hh (by omega)).2 (by decide)
  have hzBit : belowBit2159 z.val=0 := by change belowBit2159 2=0; decide
  have hgClass (g : BelowIx2159 h) : d (ρ.symm g)=1 ↔ S g=0 ∧ g≠z := by
    let i := ρ.symm g
    have hv : belowPrimary2159 h i.val=g.val := by
      rw [←below_primary_fin_val_2159 hh]
      exact congrArg Fin.val (Equiv.apply_symm_apply ρ g)
    have hp := below_primary_hit_2159 hh i.isLt
    rw [hv] at hp
    change (S g=0 ∧ g.val≠2 ↔ belowPair2159 h i.val=1) at hp
    rw [below_class_one_2159]
    exact hp.symm.trans (and_congr_right (fun _ => ⟨fun hn he => hn (congrArg Fin.val he),
      fun hn he => hn (Fin.ext he)⟩))
  have hdZ : d (ρ.symm z)=0 := by
    have hn : d (ρ.symm z)≠1 := fun he => ((hgClass z).1 he).2 rfl
    have hh' := (d (ρ.symm z)).isLt
    apply Fin.ext
    have hn' : (d (ρ.symm z)).val≠1 := fun he => hn (Fin.ext he)
    change (d (ρ.symm z)).val=0
    omega
  have hQz0 : Q 0 z=m := by
    change (if d (ρ.symm z)=0 then belowBase2159 h m 0 else 0)+(if z=z ∧ (0:Fin 2)=1 then h*(2*h+1) else 0)=m
    simp [hdZ,belowBase2159]
  have hQz1 : Q 1 z=h*(2*h+1) := by
    change (if d (ρ.symm z)=1 then belowBase2159 h m 1 else 0)+(if z=z ∧ (1:Fin 2)=1 then h*(2*h+1) else 0)=h*(2*h+1)
    simp [hdZ]
  have hQregular (g : BelowIx2159 h) (hg : g≠z) (j : Fin 2) : Q j g≤m := by
    change (if d (ρ.symm g)=j then (if j=1 then m-h else m) else 0) +
      (if g=z ∧ j=1 then h*(2*h+1) else 0)≤m
    simp only [hg,false_and,if_false,add_zero]
    split_ifs <;> omega
  have hQpositive (g : BelowIx2159 h) (hg : S g=0) : m-h≤Q 1 g := by
    by_cases hz : g=z
    · subst g
      rw [hQz1]
      have he : 2*h*h+2*h = h*(2*h+1)+h := by ring
      omega
    · have he := (hgClass g).2 ⟨hg,hz⟩
      change m-h≤(if d (ρ.symm g)=1 then (if (1:Fin 2)=1 then m-h else m) else 0) +
        (if g=z ∧ (1:Fin 2)=1 then h*(2*h+1) else 0)
      simp [he,hz]
  let plan := purePlans98_of_grouped_next d (belowAlloc2159 h m hh) M Q Fin.val
    (fun i g => i≠g ∧ finRotate a i≠g)
    (below_allocation_row_2159 hh (by omega)) (below_allocation_col_2159 hh)
    (below_allocation_chunks_2159 hh hm) (below_allocation_legal_2159 hh)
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
    have hi := hbit (finRotate (4*h+1) i)
    change 2*m-(m+belowBit2159 (finRotate (4*h+1) i).val)+belowPair2159 h i.val=m+belowBit2159 i.val
    unfold belowPair2159
    rw [←below_next_val_2159 hh]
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
    by_cases hz : g=z
    · subst g
      rw [hQz0,hQz1,ht,hzS,Nat.sub_zero,hM,hzBit]
      rw [show 2*m-(m+0)=m by omega]
      exact below_special_slot_arith_2159 hh hm
    · have hcap : m-1≤2*m-M g := by rw [hM]; have := hbit g; omega
      exact (below_regular_slot_arith_2159 (by omega) (by rw [ht]; have := hSle g; omega)
        (hQregular g hz 0) (hQregular g hz 1)).trans hcap
  · intro g
    rw [htotal,Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one, zero_mul,one_mul,zero_add]
    change ((((2*m-M g)*t g:ℕ)):ℤ)-((a*m+h-M g-M ((finRotate a).symm g):ℕ):ℤ)≤(Q 1 g:ℤ)
    have hb := below_signed_arith_2159 hh hm (show belowBit2159 g.val+belowBit2159 ((finRotate a).symm g).val≤1 by rw [←hS]; exact hSle g)
    rw [←hS] at hb
    have hfin : (if S g=0 then ((m-h:ℕ):ℤ) else 0)≤(Q 1 g:ℤ) := by
      split_ifs with hg
      · exact_mod_cast hQpositive g hg
      · exact Int.natCast_nonneg (Q 1 g)
    have hx' : (((2*m-M g)*t g : ℕ):ℤ)-((a*m+h-M g-M ((finRotate a).symm g):ℕ):ℤ)≤(if S g=0 then ((m-h:ℕ):ℤ) else 0) := by
      simpa only [t,hM,a] using hb
    exact hx'.trans hfin
#print axioms grid_below_q_symbolic_2159
end RectangularH3.EarlyTransport46
