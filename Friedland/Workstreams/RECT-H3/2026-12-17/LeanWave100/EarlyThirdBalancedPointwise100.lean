import EarlyThirdParity100
import EarlyThirdRankWindow100
import EarlyBalancedParity100

/-! Apply the exact even/odd demand table to every actual balanced owner,
including the edge through cyclic wraparound. -/
namespace RectangularH3.EarlyTransport46
open scoped Nat BigOperators

theorem rotate_no_fix100 {a : ℕ} (ha : 2≤a) (i : Fin a) : finRotate a i ≠ i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  by_cases h : i=Fin.last n
  · subst i
    rw [finRotate_last]
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_zero,Fin.val_last] at he
    omega
  · intro ht
    have ht' := congrArg Fin.val ht
    rw [coe_finRotate_of_ne_last h] at ht'
    omega

theorem third_balanced_head_le_rank100 {a R : ℕ} (ha : 2≤a) (g : Fin a) :
    balancedOwner100 a R g + balancedOwner100 a R ((finRotate a).symm g) ≤ R := by
  classical
  let u := (finRotate a).symm g
  have hu : u ≠ g := by
    intro h
    have he := congrArg (finRotate a) h
    have hh : finRotate a u = g := (finRotate a).apply_symm_apply g
    exact rotate_no_fix100 ha g (he.symm.trans hh)
  have hs : (∑ i ∈ ({g,u} : Finset (Fin a)), balancedOwner100 a R i) ≤
      ∑ i : Fin a, balancedOwner100 a R i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (Ne.symm hu),balanced_owner_total100 (by omega : 0<a)] at hs
  exact hs

theorem third_balanced_pointwise100 {a b : ℕ}
    (ha : 25≤a) (hb : 6*a≤b) (wide : 696≤b)
    (hfour : expected a b (a+b+1) ≠ (a*(2*b+3)) ⌈/⌉ 4) :
    let R := expected a b (a+b+1)
    let m := b/2
    let M := balancedOwner100 a R
    let A := finRotate a
    (348≤m ∧ 3*a≤m) ∧
    (∀ g, m≤M g ∧ M g≤m+2 ∧ M g≤b) ∧
    (∀ g, b+1 ≤ M g+M (A.symm g) ∧
      M g+M (A.symm g)≤b+2 ∧ M g+M (A.symm g)≤R) ∧
    ∀ g, let X := thirdDemand100 b (a+b+1) R (M (A.symm g)) (M g)
      a-1 ≤ (a+b+1)-(M g+M (A.symm g)) ∧ m-1≤b-M g ∧
      (m:ℤ)≤4*X ∧ X≤2*(m:ℤ)+3 := by
  let R := expected a b (a+b+1)
  let m := b/2
  let M := balancedOwner100 a R
  let A := finRotate a
  have hm : 3*a≤m := by dsimp [m]; omega
  have hm' : 348≤m := by dsimp [m]; omega
  have ha' : 0<a := by omega
  obtain ⟨lo,hi⟩ := third_gap_rank_window100 ha hb hfour
  change a*(7*b+9)≤7*(2*R) at lo
  change 2*(2*R)<a*(2*b+3) at hi
  have hpair (g : Fin a) : b+1≤ M g+M (A.symm g) ∧
      M g+M (A.symm g)≤b+2 ∧ M g+M (A.symm g)≤R := by
    have h := third_degree_two_classes100 ha' lo hi (A.symm g)
    unfold thirdDegree100 at h
    change M (A.symm g)+M (A (A.symm g))-b = 1 ∨
      M (A.symm g)+M (A (A.symm g))-b = 2 at h
    rw [A.apply_symm_apply] at h
    exact ⟨by omega,by omega,third_balanced_head_le_rank100 (by omega) g⟩
  refine ⟨⟨hm',hm⟩,?_,hpair,?_⟩
  · have hpar : b=2*m ∨ b=2*m+1 := by dsimp [m]; omega
    rcases hpar with hpar|hpar
    · rw [hpar] at lo hi
      obtain ⟨_,_,_,hv⟩ := third_even_owner100 ha' lo hi
      intro g
      change m ≤ M g ∧ M g ≤ m+2 ∧ M g ≤ b
      have hh := hv g
      change M g=m ∨ M g=m+1 at hh
      omega
    · rw [hpar] at lo hi
      obtain ⟨_,_,_,hv⟩ := third_odd_owner100 ha' lo hi
      intro g
      change m ≤ M g ∧ M g ≤ m+2 ∧ M g ≤ b
      have hh := hv g
      change M g=m+1 ∨ M g=m+2 at hh
      omega
  · intro g
    obtain ⟨hp₁,hp₂,hp₃⟩ := hpair g
    have hpar : b=2*m ∨ b=2*m+1 := by dsimp [m]; omega
    change a-1≤(a+b+1)-(M g+M (A.symm g)) ∧ m-1≤b-M g ∧
      (m:ℤ)≤4*thirdDemand100 b (a+b+1) R (M (A.symm g)) (M g) ∧
      thirdDemand100 b (a+b+1) R (M (A.symm g)) (M g)≤2*(m:ℤ)+3
    rcases hpar with hpar|hpar
    · rw [hpar] at lo hi
      obtain ⟨hR,_,hh,hv⟩ := third_even_owner100 ha' lo hi
      have H := third_even_pointwise100 (u:=M (A.symm g)) (v:=M g) ha hm (le_of_lt hh)
        (hv (A.symm g)) (hv g) (by omega) (by omega)
      simpa only [hR,←hpar] using H
    · rw [hpar] at lo hi
      obtain ⟨hR,_,hh,hv⟩ := third_odd_owner100 ha' lo hi
      have H := third_odd_pointwise100 (u:=M (A.symm g)) (v:=M g) ha hm (le_of_lt hh)
        (hv (A.symm g)) (hv g) (by omega) (by omega)
      have hc : a+2*m+2 = a+b+1 := by omega
      simpa only [hR,←hpar,hc] using H

#print axioms third_balanced_pointwise100
end RectangularH3.EarlyTransport46
