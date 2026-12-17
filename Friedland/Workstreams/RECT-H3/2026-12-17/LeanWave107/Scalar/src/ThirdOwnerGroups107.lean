import EarlyBalancedOwners100

/-! Third-gap owner arithmetic, including the wrap-around pair. Counting
classes by total degree and identifying the constant-size class dispenses
with evaluating the cyclic owner word or enumerating its support. -/

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem third_owner_groups107 {a b m r n₁ n₂ N₁ N₂ : ℕ}
    (ha : 8 ≤ a) (hpar : b=2*m ∨ b+1=2*m)
    (hm : m*a ≤ r) (hm' : r < (m+1)*a)
    (hcnt : n₁+n₂=a) (hnt : a*(b+1)+n₂=2*r)
    (hn₁ : 4≤n₁)
    (hmass : N₁+N₂=r)
    (hpar₁ : b+1=2*m → N₁=n₁*m) (hpar₂ : b=2*m → N₂=n₂*(m+1)) :
    let M := balancedOwner100 a r
    (∀ g, m ≤ M g ∧ M g ≤ m+1) ∧
    ∃ (d : Fin a → Bool)
      (cls : ∀ j : Bool, Fin (if j then n₂ else n₁) ≃ {i : Fin a // d i = j}),
    (∀ i, M i+M (finRotate a i)=b+(if d i then 2 else 1)) ∧
    (∀ i, m ≤ M (cls false i).val ∧ M (cls false i).val ≤ b-m+1) ∧
    (∀ i, b-m+1 ≤ M (cls true i).val ∧ M (cls true i).val ≤ m+1) ∧
    (∑ i,M (cls false i).val)=N₁ ∧ (∑ i,M (cls true i).val)=N₂ := by
  classical
  let M := balancedOwner100 a r
  have ha0 : 0<a := by omega
  have hratio : r/a=m := by
    have hu := (Nat.div_lt_iff_lt_mul ha0).mpr hm'
    have hl := (Nat.le_div_iff_mul_le ha0).mpr hm
    omega
  have hratio' : (2*r)/a=b+1 := by
    have hu : 2*r < (b+2)*a := by
      rw [Nat.mul_comm (b+2),show b+2=b+1+1 from rfl,Nat.mul_add a (b+1),Nat.mul_one]
      omega
    have hl : (b+1)*a ≤ 2*r := by rw [Nat.mul_comm]; omega
    have hu' := (Nat.div_lt_iff_lt_mul ha0).mpr hu
    have hl' := (Nat.le_div_iff_mul_le ha0).mpr hl
    omega
  have hM (g : Fin a) : m ≤ M g ∧ M g ≤ m+1 := by
    have h := balanced_owner_bounds100 (R:=r) ha0 g
    rwa [hratio] at h
  let d (i : Fin a) : Bool := decide (M i + M (finRotate a i) = b+2)
  have hd (i : Fin a) : M i+M (finRotate a i)=b+(if d i then 2 else 1) := by
    have h := balanced_owner_pair_bounds100 (R:=r) ha0 i
    rw [hratio'] at h
    change b+1 ≤ M i+M (finRotate a i) ∧ M i+M (finRotate a i) ≤ b+1+1 at h
    simp only [d,decide_eq_true_eq]
    split <;> omega
  have hR : (∑ i,M i)=r := balanced_owner_total100 ha0
  have hc₂ : Fintype.card {i : Fin a // d i = true} = n₂ := by
    have hsum : (∑ i,(M i+M (finRotate a i))) =
        ∑ i,((b+1)+(if d i then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hd]
      cases d i <;> simp
    have hu : (∑ i, if d i then (1:ℕ) else 0) =
        Fintype.card {i : Fin a // d i=true} := by
      rw [Fintype.card_subtype (fun i => d i=true), ←Finset.sum_filter]
      simp
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate a) M,hR,
      Finset.sum_add_distrib,hu,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id] at hsum
    omega
  have hc (j : Bool) : Fintype.card {i : Fin a // d i=j} = if j then n₂ else n₁ := by
    have hp := Fintype.card_congr (Equiv.sigmaFiberEquiv d)
    rw [Fintype.card_sigma,Fintype.sum_bool,Fintype.card_fin,hc₂] at hp
    cases j
    · change Fintype.card {i : Fin a // d i=false}=n₁
      omega
    · exact hc₂
  let cls (j : Bool) : Fin (if j then n₂ else n₁) ≃ {i : Fin a // d i=j} :=
    (Fintype.equivFinOfCardEq (hc j)).symm
  have h₁ (i : Fin n₁) : m ≤ M (cls false i).val ∧ M (cls false i).val ≤ b-m+1 := by
    have h := hd (cls false i).val
    rw [(cls false i).property] at h
    have hl := (hM (finRotate a (cls false i).val)).1
    exact ⟨(hM _).1, by simp only [Bool.false_eq_true,if_false] at h; omega⟩
  have h₂ (i : Fin n₂) : b-m+1 ≤ M (cls true i).val ∧ M (cls true i).val ≤ m+1 := by
    have h := hd (cls true i).val
    rw [(cls true i).property] at h
    have hu := (hM (finRotate a (cls true i).val)).2
    exact ⟨by simp only [if_true] at h; omega, (hM _).2⟩
  refine ⟨hM,d,cls,hd,h₁,h₂,?_⟩
  have hp := Equiv.sum_comp (Equiv.sigmaFiberEquiv d) M
  change (∑ u : Σ j, {i : Fin a // d i = j}, M u.2.val) = ∑ i,M i at hp
  rw [Fintype.sum_sigma,Fintype.sum_bool,hR] at hp
  have hs : (∑ i : Fin n₁, M (cls false i).val) + (∑ i : Fin n₂, M (cls true i).val) = r := by
    rw [add_comm]
    exact (congrArg₂ (· + ·) (Equiv.sum_comp (cls true) (fun j => M j.val))
      (Equiv.sum_comp (cls false) (fun j => M j.val))).trans hp
  rcases hpar with he | ho
  · have hconstant (i : Fin n₂) : M (cls true i).val=m+1 := by
      have h := h₂ i
      omega
    have ht : (∑ i : Fin n₂, M (cls true i).val)=N₂ := by
      simp only [hconstant,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_id,hpar₂ he]
    exact ⟨by rw [ht] at hs; exact Nat.add_right_cancel (hs.trans hmass.symm),ht⟩
  · have hconstant (i : Fin n₁) : M (cls false i).val=m := by
      have h := h₁ i
      omega
    have ht : (∑ i : Fin n₁, M (cls false i).val)=N₁ := by
      simp only [hconstant,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_id,hpar₁ ho]
    exact ⟨ht,by rw [ht] at hs; exact Nat.add_left_cancel (hs.trans hmass.symm)⟩

#print axioms third_owner_groups107
end RectangularH3.EarlyTransport46
