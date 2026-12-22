import BelowTwoDonors2253
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def belowTwoClass2253 (h : ℕ) (i : BelowTwoIx2253 h) : Fin 2 :=
  ⟨belowTwoPair2253 h i.val,by have := below_two_pair_le_one2253 i.isLt; omega⟩
def belowTwoM2253 (h m : ℕ) (i : BelowTwoIx2253 h) := m+belowBit2159 i.val
def belowTwoBase2253 (h m : ℕ) (j : Fin 2) := if j=1 then m-h else m
def belowTwoSpecial2253 (h : ℕ) (hh : 2≤h) (i : BelowTwoIx2253 h) : BelowTwoIx2253 h :=
  ⟨2+belowBit2159 i.val, by unfold belowBit2159; split_ifs <;> omega⟩
def belowTwoAlloc2253 (h m : ℕ) (hh : 2≤h) (i g : BelowTwoIx2253 h) : ℕ :=
  (if g=belowTwoRho2253 h hh i then belowTwoBase2253 h m (belowTwoClass2253 h i) else 0) +
  (if g=belowTwoSpecial2253 h hh i ∧ belowTwoClass2253 h i=1 then h+belowBit2159 i.val else 0)
def belowTwoQ2253 (h m : ℕ) (hh : 2≤h) (j : Fin 2) (g : BelowTwoIx2253 h) : ℕ :=
  (if belowTwoClass2253 h ((belowTwoRho2253 h hh).symm g)=j then belowTwoBase2253 h m j else 0) +
  (if j=1 ∧ (g.val=2 ∨ g.val=3) then h*(h+(g.val-2)) else 0)

theorem below_two_class_one2253 {h : ℕ} (i : BelowTwoIx2253 h) :
    belowTwoClass2253 h i=1 ↔ belowTwoPair2253 h i.val=1 := by
  exact ⟨fun e=>congrArg Fin.val e,fun e=>Fin.ext e⟩

theorem below_two_zero_bit2253 {h : ℕ} (i : BelowTwoIx2253 h) (hi : belowTwoClass2253 h i≠1) :
    belowBit2159 i.val=0 := by
  have hp : belowTwoPair2253 h i.val≠1 := fun e => hi ((below_two_class_one2253 i).2 e)
  have hle := below_two_pair_le_one2253 i.isLt
  unfold belowTwoPair2253 at hp hle
  omega

theorem below_two_allocation_row2253 {h m : ℕ} (hh : 2≤h) (hm : h≤m) (i : BelowTwoIx2253 h) :
    (∑ g,belowTwoAlloc2253 h m hh i g)=belowTwoM2253 h m i := by
  unfold belowTwoAlloc2253 belowTwoM2253 belowTwoBase2253
  rw [Finset.sum_add_distrib]
  by_cases hi : belowTwoClass2253 h i=1
  · simp only [hi, and_true,if_true,Finset.sum_ite_eq',Finset.mem_univ]
    omega
  · simp only [hi,and_false,if_false,Finset.sum_ite_eq',Finset.mem_univ,Finset.sum_const_zero,add_zero]
    rw [below_two_zero_bit2253 i hi,add_zero]
    rfl

theorem below_two_allocation_col2253 {h m : ℕ} (hh : 2≤h) (j : Fin 2) (g : BelowTwoIx2253 h) :
    (∑ i : {i : BelowTwoIx2253 h // belowTwoClass2253 h i=j}, belowTwoAlloc2253 h m hh i.val g)=belowTwoQ2253 h m hh j g := by
  classical
  let T := {i : BelowTwoIx2253 h // belowTwoClass2253 h i=j}
  let ρ := belowTwoRho2253 h hh
  let u := ρ.symm g
  have he (i : T) : g=ρ i.val ↔ i.val=u := by
    constructor
    · intro e
      change i.val=ρ.symm g
      rw [e,Equiv.symm_apply_apply]
    · intro e
      rw [e]
      exact (Equiv.apply_symm_apply _ _).symm
  unfold belowTwoAlloc2253 belowTwoQ2253
  rw [Finset.sum_add_distrib]
  have hp : (∑ i : T, if g=ρ i.val then belowTwoBase2253 h m (belowTwoClass2253 h i.val) else 0)=
      if belowTwoClass2253 h u=j then belowTwoBase2253 h m j else 0 := by
    by_cases hu : belowTwoClass2253 h u=j
    · rw [if_pos hu,Finset.sum_eq_single (⟨u,hu⟩ : T)]
      · change (if g=ρ u then belowTwoBase2253 h m (belowTwoClass2253 h u) else 0)=_
        rw [hu,show ρ u=g from Equiv.apply_symm_apply _ _,if_pos rfl]
      · intro i _ hi
        exact if_neg (fun e=>hi (Subtype.ext ((he i).1 e)))
      · intro hx
        exact False.elim (hx (Finset.mem_univ _))
    · rw [if_neg hu]
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      intro e
      have h1 := i.property
      rw [(he i).1 e] at h1
      exact hu h1
  rw [hp]
  congr 1
  by_cases hj : j=1
  · subst j
    have hc (i : T) : belowTwoClass2253 h i.val=1 := i.property
    simp only [hc,and_true,true_and]
    let et : T ≃ BelowTwoDonor2253 h :=
        { toFun := fun i=>⟨i.val, (below_two_class_one2253 i.val).1 i.property⟩
          invFun := fun i=>⟨i.val, (below_two_class_one2253 i.val).2 i.property⟩
          left_inv := fun _=>Subtype.ext rfl
          right_inv := fun _=>Subtype.ext rfl }
    by_cases hg : g.val=2 ∨ g.val=3
    · have hk : g.val-2≤1 := by omega
      rw [if_pos hg]
      calc
        _ = ∑ i : T, if belowBit2159 i.val.val=g.val-2 then h+(g.val-2) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          have ht : g=belowTwoSpecial2253 h hh i.val ↔ belowBit2159 i.val.val=g.val-2 := by
            constructor
            · intro e
              have hv := congrArg Fin.val e
              change g.val=2+belowBit2159 i.val.val at hv
              omega
            · intro e
              apply Fin.ext
              change g.val=2+belowBit2159 i.val.val
              omega
          by_cases he : belowBit2159 i.val.val=g.val-2
          · rw [if_pos (ht.mpr he),if_pos he,he]
          · rw [if_neg (fun hn => he (ht.mp hn)),if_neg he]
        _ = ∑ i : BelowTwoDonor2253 h, if belowBit2159 i.val.val=g.val-2 then h+(g.val-2) else 0 :=
          Fintype.sum_equiv et _ _ (fun _=>rfl)
        _ = _ := below_two_remnant_sum2253 h (g.val-2) hk
    · rw [if_neg hg]
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      intro e
      have ht := congrArg Fin.val e
      change g.val=2+belowBit2159 i.val.val at ht
      have hb : belowBit2159 i.val.val≤1 := by unfold belowBit2159; split_ifs <;> omega
      exact hg (by omega)
  · have hne : ∀ i:T,belowTwoClass2253 h i.val≠1 := fun i e=>hj (i.property.symm.trans e)
    simp [hj,hne]

theorem below_two_allocation_chunks2253 {h m : ℕ} (hh : 2≤h) (hm : 2*h+1≤m) (i g : BelowTwoIx2253 h) :
    belowTwoAlloc2253 h m hh i g=0 ∨ (belowTwoClass2253 h i).val+1≤belowTwoAlloc2253 h m hh i g := by
  have hd := (belowTwoClass2253 h i).isLt
  unfold belowTwoAlloc2253 belowTwoBase2253
  split_ifs <;> omega

theorem below_two_allocation_legal2253 {h m : ℕ} (hh : 2≤h) (i g : BelowTwoIx2253 h)
    (hp : 0<belowTwoAlloc2253 h m hh i g) : i≠g ∧ finRotate (4*h+2) i≠g := by
  by_cases hg : g=belowTwoRho2253 h hh i
  · rw [hg]
    exact below_two_primary_legal2253 hh i
  have he : g=belowTwoSpecial2253 h hh i ∧ belowTwoClass2253 h i=1 := by
    by_contra hnot
    simp [belowTwoAlloc2253,hg,hnot] at hp
  have hv := congrArg Fin.val he.1
  change g.val=2+belowBit2159 i.val at hv
  have hi := i.isLt
  have hc := (below_two_pair_eq_one2253 i.isLt).1 ((below_two_class_one2253 i).1 he.2)
  have hb : belowBit2159 i.val≤1 := by unfold belowBit2159; split_ifs <;> omega
  constructor
  · intro e
    have hh' := congrArg Fin.val e
    unfold belowBit2159 at hv
    split_ifs at hv <;> omega
  · intro e
    have hh' := congrArg Fin.val e
    rw [below_two_next_val2253 hh,hv] at hh'
    unfold belowBit2159 at hh'
    split_ifs at hh' <;> omega
#print axioms below_two_allocation_row2253
#print axioms below_two_allocation_col2253
#print axioms below_two_allocation_chunks2253
#print axioms below_two_allocation_legal2253
end RectangularH3.EarlyTransport46
