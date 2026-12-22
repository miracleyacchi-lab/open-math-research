import EarlyGroupedGate0411

namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat
open EarlyTransport46

def owner (w : Fin 7→ℕ) (i : Fin 7) : ℕ :=
  8-(w (i+1)+w (i+3)+w (i+5))

def room (M : Fin 7→ℕ) (g : Fin 7) : ℕ :=
  17-(M g+M ((finRotate 7).symm g))

def need (M : Fin 7→ℕ) (g : Fin 7) : ℕ :=
  (7-M g)*room M g-(29-M g-M ((finRotate 7).symm g))

def eligible (M w : Fin 7→ℕ) (i g : Fin 7) : Prop :=
  i≠g ∧ finRotate 7 i≠g ∧ 2*w i+1≤room M g ∧ w i+1≤M i

instance (M w : Fin 7→ℕ) (i g : Fin 7) : Decidable (eligible M w i g) := by
  unfold eligible
  infer_instance

def ownerValid (w : Fin 7→ℕ) : Prop :=
  let M := owner w
  (∀ i,M i≤7) ∧ (∑ i,M i)=29 ∧
  (∀ i,M i+M (finRotate 7 i)=7+w i) ∧
  (∀ i,M i>0 → ∃ g,eligible M w i g) ∧
  (∑ g,need M g)≤∑ i,w i*M i

instance (w : Fin 7→ℕ) : Decidable (ownerValid w) := by
  unfold ownerValid
  infer_instance

def unsplit (w : Fin 7→ℕ) : Prop :=
  ∀ i,2≤w i → owner w i<2*(w i+1)

instance (w : Fin 7→ℕ) : Decidable (unsplit w) := by
  unfold unsplit
  infer_instance

def highMass (M w : Fin 7→ℕ) (ρ : Fin 7→Fin 7) (g : Fin 7) : ℕ :=
  ∑ i : Fin 7, if 2≤w i ∧ ρ i=g then w i*M i else 0

def residual (M w : Fin 7→ℕ) (ρ : Fin 7→Fin 7) (g : Fin 7) : ℕ :=
  need M g-highMass M w ρ g

def lowCap (M w : Fin 7→ℕ) (g : Fin 7) : ℕ :=
  ∑ i : Fin 7, if w i=1 ∧ eligible M w i g then M i else 0

def lowTotal (M w : Fin 7→ℕ) : ℕ :=
  ∑ i : Fin 7, if w i=1 then M i else 0

def highFeasible (w : Fin 7→ℕ) (ρ : Fin 7→Fin 7) : Prop :=
  let M := owner w
  (∀ i,2≤w i → eligible M w i (ρ i)) ∧
  (∀ g,residual M w ρ g≤lowCap M w g) ∧
  (∑ g,residual M w ρ g)≤lowTotal M w

instance (w : Fin 7→ℕ) (ρ : Fin 7→Fin 7) : Decidable (highFeasible w ρ) := by
  unfold highFeasible
  infer_instance

theorem weighted_col {n : ℕ} (d : Fin 7→Fin n) (A : Fin 7→Fin 7→ℕ)
    (g : Fin 7) :
    (∑ j : Fin n,j.val*groupedQuota0411 d A j g)=
      ∑ i : Fin 7,(d i).val*A i g := by
  classical
  unfold groupedQuota0411
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

theorem positive_edge {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A)
    (i g : Fin 7) (ha : 0<A i g) : eligible M (fun i=>(d i).val) i g := by
  obtain ⟨_,hrow,hchunk,hleg,_,_,_,_,hsize,_,_⟩ := h
  have hq : A i g≤groupedQuota0411 d A (d i) g := by
    unfold groupedQuota0411
    simpa using (Finset.single_le_sum (f:=fun k : Fin 7=>if d k=d i then A k g else 0)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ i))
  have hA : A i g≤M i := by
    rw [←hrow i]
    exact Finset.single_le_sum (fun k _ => Nat.zero_le (A i k)) (Finset.mem_univ g)
  have hc := hchunk i g
  exact ⟨(hleg i g ha).1,(hleg i g ha).2,hsize g (d i) (ha.trans_le hq),by
    change (d i).val+1≤M i
    omega⟩

theorem positive_row {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A)
    {i : Fin 7} (hi : 0<M i) : ∃ g,0<A i g := by
  by_contra! hn
  have hh : ∀ g,A i g=0 := fun g=>by have := hn g;omega
  have hr := h.2.1 i
  simp [hh] at hr
  omega

theorem need_le_weight {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A)
    (g : Fin 7) : need M g≤∑ i : Fin 7,(d i).val*A i g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hX⟩ := h
  have hh := hX g
  dsimp only at hh
  rw [weighted_col] at hh
  unfold need room
  omega

theorem owner_necessary {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A) :
    let w : Fin 7→ℕ := fun i=>(d i).val
    (∀ i,w i≤4) ∧ (∑ i,w i)=9 ∧ M=owner w ∧ ownerValid w := by
  dsimp only
  let w : Fin 7→ℕ := fun i=>(d i).val
  have hold := h
  obtain ⟨hR,hrow,_,_,hM,_,hfull,hclass,_,_,_⟩ := h
  have hpair (i : Fin 7) : M i+M (finRotate 7 i)=7+w i := by
    have hh := hclass i
    have hb := hM (finRotate 7 i)
    dsimp [w]
    omega
  have hD (i : Fin 7) : w i≤4 := by
    by_cases hi : M i=0
    · have hp := hpair i
      have hM' := hM (finRotate 7 i)
      omega
    · obtain ⟨g,hg⟩ := positive_row hold (Nat.pos_of_ne_zero hi)
      have he := (positive_edge hold i g hg).2.2.1
      have hh := hfull g
      unfold room at he
      change 2*w i+1≤17-(M g+M ((finRotate 7).symm g)) at he
      omega
  have hp0 : M 0+M 1=7+w 0 := by simpa only [show finRotate 7 0=1 by decide] using hpair 0
  have hp1 : M 1+M 2=7+w 1 := by simpa only [show finRotate 7 1=2 by decide] using hpair 1
  have hp2 : M 2+M 3=7+w 2 := by simpa only [show finRotate 7 2=3 by decide] using hpair 2
  have hp3 : M 3+M 4=7+w 3 := by simpa only [show finRotate 7 3=4 by decide] using hpair 3
  have hp4 : M 4+M 5=7+w 4 := by simpa only [show finRotate 7 4=5 by decide] using hpair 4
  have hp5 : M 5+M 6=7+w 5 := by simpa only [show finRotate 7 5=6 by decide] using hpair 5
  have hp6 : M 6+M 0=7+w 6 := by simpa only [show finRotate 7 6=0 by decide] using hpair 6
  have hRf := hR
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hRf
  change M 0+(M 1+(M 2+(M 3+(M 4+(M 5+M 6)))))=29 at hRf
  have hsum : (∑ i,w i)=9 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
        Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change w 0+(w 1+(w 2+(w 3+(w 4+(w 5+w 6)))))=9
    omega
  have hm0 : M 0=owner w 0 := by change M 0=8-(w 1+w 3+w 5);omega
  have hm1 : M 1=owner w 1 := by change M 1=8-(w 2+w 4+w 6);omega
  have hm2 : M 2=owner w 2 := by change M 2=8-(w 3+w 5+w 0);omega
  have hm3 : M 3=owner w 3 := by change M 3=8-(w 4+w 6+w 1);omega
  have hm4 : M 4=owner w 4 := by change M 4=8-(w 5+w 0+w 2);omega
  have hm5 : M 5=owner w 5 := by change M 5=8-(w 6+w 1+w 3);omega
  have hm6 : M 6=owner w 6 := by change M 6=8-(w 0+w 2+w 4);omega
  have he : M=owner w := by
    funext i
    fin_cases i <;> assumption
  have hglobal : (∑ g,need M g)≤∑ i,w i*M i := by
    calc
      _ ≤ ∑ g : Fin 7,∑ i : Fin 7,w i*A i g :=
        Finset.sum_le_sum (fun g _ => need_le_weight hold g)
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [←Finset.mul_sum,hrow]
  refine ⟨hD,hsum,he,?_⟩
  unfold ownerValid
  rw [←he]
  dsimp only
  exact ⟨hM,hR,hpair,fun i hi=>by
    obtain ⟨g,hg⟩ := positive_row hold hi
    exact ⟨g,positive_edge hold i g hg⟩,hglobal⟩

#print axioms owner_necessary
end RectangularH3.Backwards107.M3Check0534
