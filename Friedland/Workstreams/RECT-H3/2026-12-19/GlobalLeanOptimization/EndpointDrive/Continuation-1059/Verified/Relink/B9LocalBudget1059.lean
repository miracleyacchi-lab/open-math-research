import P44RankTopScope1015

namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

/-- Necessary local receiver equations. At four owners there are only
    two legal foreign sources into any target row. -/
def fourReceiverNeed1059 (b c r : Nat) (M : Fin 4 → Nat) (g : Fin 4) (x y : Nat) : Prop :=
  let i := g+1
  let j := g+2
  let u := M i+M (finRotate 4 i)-b
  let v := M j+M (finRotate 4 j)-b
  let T := c-(M g+M ((finRotate 4).symm g))
  x≤M i ∧ y≤M j ∧
  (x=0 ∨ u+1≤x) ∧ (y=0 ∨ v+1≤y) ∧
  (x=0 ∨ 2*u+1≤T) ∧ (y=0 ∨ 2*v+1≤T) ∧
  (if u=v then (u+1)*((x+y+T-1)/T)
    else (u+1)*((x+T-1)/T)+(v+1)*((y+T-1)/T))≤b-M g ∧
  (b-M g)*T ≤ (r-M g-M ((finRotate 4).symm g)) + u*x+v*y

theorem four_grouped_receiver_need1059 {b c r n : ℕ}
    (M : Fin 4→ℕ) (d : Fin 4→Fin n) (A : Fin 4→Fin 4→ℕ)
    (h : GroupedBudget0411 b c r M d A) (g : Fin 4) :
    ∃ x y, fourReceiverNeed1059 b c r M g x y := by
  classical
  obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hS,hK,hX⟩ := h
  let i : Fin 4 := g+1
  let j : Fin 4 := g+2
  let x := A i g
  let y := A j g
  let u := (d i).val
  let v := (d j).val
  let T := c-(M g+M ((finRotate 4).symm g))
  have hT : 0<T := Nat.sub_pos_of_lt (hct g)
  have hd (k : Fin 4) : (d k).val=M k+M (finRotate 4 k)-b := by
    have h1 := hclass k
    have h2 := hM (finRotate 4 k)
    omega
  have hzero (k : Fin 4) (hk1 : k≠i) (hk2 : k≠j) : A k g=0 := by
    by_contra! hnon
    have hleg := hlegal k g (by omega : 0<A k g)
    fin_cases k <;> fin_cases g <;> simp [i,j,finRotate_apply] at hleg hk1 hk2
  have hne : i≠j := by
    fin_cases g <;> decide
  have hQ (l : Fin n) : groupedQuota0411 d A l g =
      (if d i=l then x else 0)+(if d j=l then y else 0) := by
    unfold groupedQuota0411
    rw [←Finset.sum_subset (show ({i,j} : Finset (Fin 4))⊆Finset.univ by simp)]
    · simp [hne,x,y]
    · intro k _ hk
      have hi : k≠i := by intro h'; apply hk; simp [h']
      have hj : k≠j := by intro h'; apply hk; simp [h']
      simp [hzero k hi hj]
  have hbound (k : Fin 4) : A k g≤M k := by
    rw [←hrow k]
    exact Finset.single_le_sum (f:=A k) (fun _ _=>Nat.zero_le _) (Finset.mem_univ g)
  have hsx : x=0 ∨ 2*u+1≤T := by
    by_cases hx : x=0
    · exact .inl hx
    · right
      apply hS g (d i)
      rw [hQ]
      simp
      omega
  have hsy : y=0 ∨ 2*v+1≤T := by
    by_cases hy : y=0
    · exact .inl hy
    · right
      apply hS g (d j)
      rw [hQ]
      simp
      omega
  have hcost := hK g
  change (∑ l : Fin n, (l.val+1)*((groupedQuota0411 d A l g+T-1)/T))≤b-M g at hcost
  simp only [hQ] at hcost
  have hcost' : (if u=v then (u+1)*((x+y+T-1)/T)
      else (u+1)*((x+T-1)/T)+(v+1)*((y+T-1)/T))≤b-M g := by
    by_cases hEq : d i=d j
    · have hu : u=v := congrArg Fin.val hEq
      have hcost0 : ∑ l : Fin n, (l.val+1)*
          (((if d i=l then x else 0)+(if d j=l then y else 0)+T-1)/T) =
          (u+1)*((x+y+T-1)/T) := by
        rw [Finset.sum_eq_single (d i)]
        · simp [hEq,u]
        · intro l _ hl
          have hdi : d i≠l := Ne.symm hl
          have hdj : d j≠l := hEq ▸ hdi
          simp [hdi,hdj,Nat.div_eq_of_lt (show T-1<T by omega)]
        · simp
      rw [if_pos hu]
      rwa [hcost0] at hcost
    · have hu : u≠v := fun h' => hEq (Fin.ext h')
      have hcost0 : ∑ l : Fin n, (l.val+1)*
          (((if d i=l then x else 0)+(if d j=l then y else 0)+T-1)/T) =
          (u+1)*((x+T-1)/T)+(v+1)*((y+T-1)/T) := by
        rw [←Finset.sum_subset (show ({d i,d j} : Finset (Fin n))⊆Finset.univ by simp)]
        · simp [hEq,Ne.symm hEq,u,v]
        · intro l _ hl
          have hdi : d i≠l := by intro h';apply hl;simp [←h']
          have hdj : d j≠l := by intro h';apply hl;simp [←h']
          simp [hdi,hdj,Nat.div_eq_of_lt (show T-1<T by omega)]
      rw [if_neg hu]
      rwa [hcost0] at hcost
  have hdel := hX g
  simp only [hQ,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero] at hdel
  have hdel0 : (∑ l : Fin n, if d i=l then l.val*x else 0)=u*x := by simp [u,eq_comm]
  have hdel1 : (∑ l : Fin n, if d j=l then l.val*y else 0)=v*y := by simp [v,eq_comm]
  rw [hdel0,hdel1] at hdel
  have hdel' : (b-M g)*T≤r-M g-M ((finRotate 4).symm g)+u*x+v*y := by
    change (((b-M g)*T : ℕ):ℤ) - ((r-M g-M ((finRotate 4).symm g):ℕ):ℤ) ≤ ↑(u*x+v*y) at hdel
    omega
  refine ⟨x,y,?_⟩
  change x≤M i ∧ y≤M j ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [←hd i,←hd j]
  exact ⟨hbound i,hbound j,hsize i g,hsize j g,hsx,hsy,hcost',hdel'⟩

#print axioms four_grouped_receiver_need1059
end RectangularH3.Backwards107
