import BelowQDonors2159
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def belowClass2159 (h : ℕ) (i : BelowIx2159 h) : Fin 2 :=
  ⟨belowPair2159 h i.val,by have := below_pair_le_one_2159 i.isLt; omega⟩
def belowSpecial2159 (h : ℕ) (hh : 2≤h) : BelowIx2159 h := ⟨2,by omega⟩
def belowM2159 (h m : ℕ) (i : BelowIx2159 h) := m+belowBit2159 i.val
def belowBase2159 (h m : ℕ) (j : Fin 2) := if j=1 then m-h else m
def belowAlloc2159 (h m : ℕ) (hh : 2≤h) (i g : BelowIx2159 h) : ℕ :=
  (if g=belowRho2159 h hh i then belowBase2159 h m (belowClass2159 h i) else 0) +
  (if g=belowSpecial2159 h hh ∧ belowClass2159 h i=1 then h+belowBit2159 i.val else 0)
def belowQ2159 (h m : ℕ) (hh : 2≤h) (j : Fin 2) (g : BelowIx2159 h) : ℕ :=
  (if belowClass2159 h ((belowRho2159 h hh).symm g)=j then belowBase2159 h m j else 0) +
  (if g=belowSpecial2159 h hh ∧ j=1 then h*(2*h+1) else 0)

theorem below_class_one_2159 {h : ℕ} (i : BelowIx2159 h) :
    belowClass2159 h i=1 ↔ belowPair2159 h i.val=1 := by
  exact ⟨fun e=>congrArg Fin.val e,fun e=>Fin.ext e⟩

theorem below_zero_bit_2159 {h : ℕ} (i : BelowIx2159 h) (hi : belowClass2159 h i≠1) :
    belowBit2159 i.val=0 := by
  have hp : belowPair2159 h i.val≠1 := fun e => hi ((below_class_one_2159 i).2 e)
  have hle := below_pair_le_one_2159 i.isLt
  unfold belowPair2159 at hp hle
  omega

theorem below_allocation_row_2159 {h m : ℕ} (hh : 2≤h) (hm : h≤m) (i : BelowIx2159 h) :
    (∑ g,belowAlloc2159 h m hh i g)=belowM2159 h m i := by
  unfold belowAlloc2159 belowM2159 belowBase2159
  rw [Finset.sum_add_distrib]
  by_cases hi : belowClass2159 h i=1
  · simp only [hi, and_true,if_true,Finset.sum_ite_eq',Finset.mem_univ]
    omega
  · simp only [hi,and_false,if_false,Finset.sum_ite_eq',Finset.mem_univ,Finset.sum_const_zero,add_zero]
    rw [below_zero_bit_2159 i hi,add_zero]
    rfl

theorem below_allocation_col_2159 {h m : ℕ} (hh : 2≤h) (j : Fin 2) (g : BelowIx2159 h) :
    (∑ i : {i : BelowIx2159 h // belowClass2159 h i=j}, belowAlloc2159 h m hh i.val g)=belowQ2159 h m hh j g := by
  classical
  let T := {i : BelowIx2159 h // belowClass2159 h i=j}
  let ρ := belowRho2159 h hh
  let u := ρ.symm g
  have he (i : T) : g=ρ i.val ↔ i.val=u := by
    constructor
    · intro e
      change i.val=ρ.symm g
      rw [e,Equiv.symm_apply_apply]
    · intro e
      rw [e]
      exact (Equiv.apply_symm_apply _ _).symm
  unfold belowAlloc2159 belowQ2159
  rw [Finset.sum_add_distrib]
  have hp : (∑ i : T, if g=ρ i.val then belowBase2159 h m (belowClass2159 h i.val) else 0)=
      if belowClass2159 h u=j then belowBase2159 h m j else 0 := by
    by_cases hu : belowClass2159 h u=j
    · rw [if_pos hu,Finset.sum_eq_single (⟨u,hu⟩ : T)]
      · change (if g=ρ u then belowBase2159 h m (belowClass2159 h u) else 0)=_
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
  by_cases hg : g=belowSpecial2159 h hh
  · by_cases hj : j=1
    · subst j
      simp only [hg,true_and,if_true]
      have hs (i : T) : belowClass2159 h i.val=1 := i.property
      simp only [hs,if_true]
      let et : T ≃ BelowDonor2159 h :=
        { toFun := fun i=>⟨i.val, (below_class_one_2159 i.val).1 i.property⟩
          invFun := fun i=>⟨i.val, (below_class_one_2159 i.val).2 i.property⟩
          left_inv := fun _=>Subtype.ext rfl
          right_inv := fun _=>Subtype.ext rfl }
      exact (Fintype.sum_equiv et _ _ (fun _=>rfl)).trans (below_remnant_sum_2159 h)
    · simp [hg,hj,show ∀ i:T,belowClass2159 h i.val≠1 by intro i e; exact hj (i.property.symm.trans e)]
  · simp [hg]

theorem below_allocation_chunks_2159 {h m : ℕ} (hh : 2≤h) (hm : 2*h+1≤m) (i g : BelowIx2159 h) :
    belowAlloc2159 h m hh i g=0 ∨ (belowClass2159 h i).val+1≤belowAlloc2159 h m hh i g := by
  have hd := (belowClass2159 h i).isLt
  unfold belowAlloc2159 belowBase2159
  split_ifs <;> omega

theorem below_allocation_legal_2159 {h m : ℕ} (hh : 2≤h) (i g : BelowIx2159 h)
    (hp : 0<belowAlloc2159 h m hh i g) : i≠g ∧ finRotate (4*h+1) i≠g := by
  by_cases hg : g=belowRho2159 h hh i
  · rw [hg]
    exact below_primary_legal_2159 hh i
  have he : g=belowSpecial2159 h hh ∧ belowClass2159 h i=1 := by
    by_contra hnot
    simp [belowAlloc2159,hg,hnot] at hp
  have hv : g.val=2 := congrArg Fin.val he.1
  have hi := i.isLt
  have hc := (below_pair_eq_one_2159 i.isLt).1 ((below_class_one_2159 i).1 he.2)
  constructor
  · intro e
    have hh' := congrArg Fin.val e
    omega
  · intro e
    have hh' := congrArg Fin.val e
    rw [below_next_val_2159 hh,hv] at hh'
    split_ifs at hh'; omega
#print axioms below_allocation_row_2159
#print axioms below_allocation_col_2159
#print axioms below_allocation_chunks_2159
#print axioms below_allocation_legal_2159
end RectangularH3.EarlyTransport46
