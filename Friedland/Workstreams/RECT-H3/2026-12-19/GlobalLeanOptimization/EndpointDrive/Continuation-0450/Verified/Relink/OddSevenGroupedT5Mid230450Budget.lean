import EarlyGroupedGate0411

namespace RectangularH3.EarlyTransport46.OddSevenGroupedT5Mid230450
open scoped BigOperators Nat
open RectangularH3.Backwards107

def U (i : Fin 7) : ℕ := (#[1,1,3,2,2,1,2] : Array ℕ)[i.val]!
def d (i : Fin 7) : Fin 5 := (#[1,3,4,3,2,2,2] : Array (Fin 5))[i.val]!
def W (i g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,1],#[0,0,0,0,0,1,0],#[0,1,0,0,0,0,0],#[1,0,0,0,0,0,0],#[0,0,0,0,0,0,1],#[0,0,0,0,1,0,0],#[0,0,1,0,0,0,0]] : Array (Array ℕ))[i.val]!)[g.val]!
def C (i g : Fin 7) : ℕ := ((#[#[0,0,0,22,0,0,2],#[0,0,0,0,0,24,0],#[0,26,0,0,0,0,0],#[6,0,0,0,0,0,19],#[0,0,0,22,0,0,3],#[21,0,0,0,3,0,0],#[0,0,12,0,13,0,0]] : Array (Array ℕ))[i.val]!)[g.val]!
def M (n : ℕ) (i : Fin 7) : ℕ := 23+n+U i
def A (n : ℕ) (i g : Fin 7) : ℕ := n*W i g+C i g
def QW (j : Fin 5) (g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,1],#[0,0,1,0,1,0,1],#[1,0,0,0,0,1,0],#[0,1,0,0,0,0,0]] : Array (Array ℕ))[j.val]!)[g.val]!
def QC (j : Fin 5) (g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,0],#[0,0,0,22,0,0,2],#[21,0,12,22,16,0,3],#[6,0,0,0,0,24,19],#[0,26,0,0,0,0,0]] : Array (Array ℕ))[j.val]!)[g.val]!
def T (g : Fin 7) : ℕ := 10-(d ((finRotate 7).symm g)).val

theorem W_rows : ∀ i, (∑ g,W i g)=1 := by decide +kernel
theorem C_rows : ∀ i, (∑ g,C i g)=23+U i := by decide +kernel
theorem U_total : (∑ i,U i)=12 := by decide +kernel
theorem U_bound : ∀ i,U i≤3 := by decide +kernel
theorem U_pair : ∀ i,U i+U (finRotate 7 i)=1+(d i).val := by decide +kernel
theorem edge : ∀ i g,(0<W i g ∨ 0<C i g) →
    ((d i).val+1≤C i g) ∧ (i≠g ∧ finRotate 7 i≠g) := by decide +kernel
theorem coeff_exact : ∀ j g,
    (∑ i, if d i=j then W i g else 0)=QW j g ∧
    (∑ i, if d i=j then C i g else 0)=QC j g := by decide +kernel
theorem quota_active : ∀ j g,
    (0<QW j g ∨ 0<QC j g) → 2*j.val+1≤T g := by decide +kernel

theorem quota_formula (n : ℕ) (j : Fin 5) (g : Fin 7) :
    groupedQuota0411 d (A n) j g=n*QW j g+QC j g := by
  unfold groupedQuota0411
  have term (i : Fin 7) :
      (if d i=j then A n i g else 0)=
        n*(if d i=j then W i g else 0)+(if d i=j then C i g else 0) := by
    by_cases hD : d i=j <;> simp [A,hD]
  simp_rw [term,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [(coeff_exact j g).1,(coeff_exact j g).2]

theorem total (n : ℕ) : (∑ i,M n i)=7*(23+n)+12 := by
  simp [M,Finset.sum_add_distrib,U_total,Finset.sum_const]

theorem row (n : ℕ) (i : Fin 7) : (∑ g,A n i g)=M n i := by
  unfold A
  rw [Finset.sum_add_distrib,←Finset.mul_sum,W_rows,C_rows]
  simp only [Nat.mul_one,M]
  omega

theorem A_support (n : ℕ) (i g : Fin 7) (h : 0<A n i g) : 0<W i g ∨ 0<C i g := by
  by_contra! hz
  have hw : W i g=0 := by omega
  have hc : C i g=0 := by omega
  simp [A,hw,hc] at h

theorem chunks (n : ℕ) (i g : Fin 7) :
    A n i g=0 ∨ (d i).val+1≤A n i g := by
  by_cases h : A n i g=0
  · exact Or.inl h
  right
  have hC := (edge i g (A_support n i g (Nat.pos_of_ne_zero h))).1
  unfold A
  omega

theorem legal (n : ℕ) (i g : Fin 7) (h : 0<A n i g) :
    i≠g ∧ finRotate 7 i≠g := (edge i g (A_support n i g h)).2

theorem owner_bound (n : ℕ) (g : Fin 7) :
    M n g≤2*(23+n)+1 := by
  have := U_bound g
  unfold M
  omega

theorem pair (n : ℕ) (g : Fin 7) :
    M n g+M n ((finRotate 7).symm g)=
      2*(23+n)+1+(d ((finRotate 7).symm g)).val := by
  have h := U_pair ((finRotate 7).symm g)
  rw [Equiv.apply_symm_apply] at h
  unfold M
  omega

theorem room (n : ℕ) (g : Fin 7) : M n g+M n ((finRotate 7).symm g)<2*(23+n)+11 := by
  have hd := (d ((finRotate 7).symm g)).isLt
  rw [pair]
  omega

theorem full (n : ℕ) (g : Fin 7) :
    2*(23+n)+1≤M n g+M n ((finRotate 7).symm g) := by
  rw [pair]
  omega

theorem t_exact (n : ℕ) (g : Fin 7) :
    2*(23+n)+11-(M n g+M n ((finRotate 7).symm g))=T g := by
  rw [pair]
  unfold T
  omega

theorem class_exact (n : ℕ) (i : Fin 7) :
    2*(23+n)+1-M n (finRotate 7 i)+(d i).val=M n i := by
  have h := U_pair i
  have hb := owner_bound n (finRotate 7 i)
  unfold M at *
  omega

theorem actual_size (n : ℕ) (g : Fin 7) (j : Fin 5)
    (h : 0<groupedQuota0411 d (A n) j g) :
    2*j.val+1≤2*(23+n)+11-(M n g+M n ((finRotate 7).symm g)) := by
  rw [t_exact]
  apply quota_active j g
  by_contra! hz
  have hw : QW j g=0 := by omega
  have hc : QC j g=0 := by omega
  rw [quota_formula,hw,hc] at h
  simp at h

#print axioms quota_formula
#print axioms class_exact
#print axioms actual_size
end RectangularH3.EarlyTransport46.OddSevenGroupedT5Mid230450


namespace RectangularH3.EarlyTransport46.OddSevenGroupedT5Mid230450
open scoped BigOperators Nat
open RectangularH3.Backwards107

private theorem slot0 (n : ℕ) (_hu : n≤51) :
    (∑ j : Fin 5,(j.val+1)*((groupedQuota0411 d (A n) j 0+T 0-1)/T 0))≤
      2*(23+n)+1-M n 0 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*((n*0+0+8-1)/8)+(2*((n*0+0+8-1)/8)+(3*((n*0+21+8-1)/8)+(4*((n*1+6+8-1)/8)+(5*((n*0+0+8-1)/8)))))≤2*(23+n)+1-(23+n+1)
  omega

private theorem slot1 (n : ℕ) (_hu : n≤51) :
    (∑ j : Fin 5,(j.val+1)*((groupedQuota0411 d (A n) j 1+T 1-1)/T 1))≤
      2*(23+n)+1-M n 1 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*((n*0+0+9-1)/9)+(2*((n*0+0+9-1)/9)+(3*((n*0+0+9-1)/9)+(4*((n*0+0+9-1)/9)+(5*((n*1+26+9-1)/9)))))≤2*(23+n)+1-(23+n+1)
  omega

private theorem slot2 (n : ℕ) (_hu : n≤51) :
    (∑ j : Fin 5,(j.val+1)*((groupedQuota0411 d (A n) j 2+T 2-1)/T 2))≤
      2*(23+n)+1-M n 2 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*((n*0+0+7-1)/7)+(2*((n*0+0+7-1)/7)+(3*((n*1+12+7-1)/7)+(4*((n*0+0+7-1)/7)+(5*((n*0+0+7-1)/7)))))≤2*(23+n)+1-(23+n+3)
  omega

private theorem slot3 (n : ℕ) (_hu : n≤51) :
    (∑ j : Fin 5,(j.val+1)*((groupedQuota0411 d (A n) j 3+T 3-1)/T 3))≤
      2*(23+n)+1-M n 3 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*((n*0+0+6-1)/6)+(2*((n*0+22+6-1)/6)+(3*((n*0+22+6-1)/6)+(4*((n*0+0+6-1)/6)+(5*((n*0+0+6-1)/6)))))≤2*(23+n)+1-(23+n+2)
  omega

private theorem slot4 (n : ℕ) (_hu : n≤51) :
    (∑ j : Fin 5,(j.val+1)*((groupedQuota0411 d (A n) j 4+T 4-1)/T 4))≤
      2*(23+n)+1-M n 4 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*((n*0+0+7-1)/7)+(2*((n*0+0+7-1)/7)+(3*((n*1+16+7-1)/7)+(4*((n*0+0+7-1)/7)+(5*((n*0+0+7-1)/7)))))≤2*(23+n)+1-(23+n+2)
  omega

private theorem slot5 (n : ℕ) (_hu : n≤51) :
    (∑ j : Fin 5,(j.val+1)*((groupedQuota0411 d (A n) j 5+T 5-1)/T 5))≤
      2*(23+n)+1-M n 5 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*((n*0+0+8-1)/8)+(2*((n*0+0+8-1)/8)+(3*((n*0+0+8-1)/8)+(4*((n*1+24+8-1)/8)+(5*((n*0+0+8-1)/8)))))≤2*(23+n)+1-(23+n+1)
  omega

private theorem slot6 (n : ℕ) (_hu : n≤51) :
    (∑ j : Fin 5,(j.val+1)*((groupedQuota0411 d (A n) j 6+T 6-1)/T 6))≤
      2*(23+n)+1-M n 6 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*((n*0+0+8-1)/8)+(2*((n*1+2+8-1)/8)+(3*((n*1+3+8-1)/8)+(4*((n*0+19+8-1)/8)+(5*((n*0+0+8-1)/8)))))≤2*(23+n)+1-(23+n+2)
  omega

private theorem delivery0 (n : ℕ) (_hu : n≤51) :
    (2*(23+n)+1-M n 0)*T 0≤7*(23+n)+12-M n 0-
      M n ((finRotate 7).symm 0)+∑ j : Fin 5,j.val*groupedQuota0411 d (A n) j 0 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(23+n)+1-(23+n+1))*8≤
    7*(23+n)+12-(23+n+1)-(23+n+2)+(0*(n*0+0)+(1*(n*0+0)+(2*(n*0+21)+(3*(n*1+6)+(4*(n*0+0))))))
  omega

private theorem delivery1 (n : ℕ) (_hu : n≤51) :
    (2*(23+n)+1-M n 1)*T 1≤7*(23+n)+12-M n 1-
      M n ((finRotate 7).symm 1)+∑ j : Fin 5,j.val*groupedQuota0411 d (A n) j 1 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(23+n)+1-(23+n+1))*9≤
    7*(23+n)+12-(23+n+1)-(23+n+1)+(0*(n*0+0)+(1*(n*0+0)+(2*(n*0+0)+(3*(n*0+0)+(4*(n*1+26))))))
  omega

private theorem delivery2 (n : ℕ) (_hu : n≤51) :
    (2*(23+n)+1-M n 2)*T 2≤7*(23+n)+12-M n 2-
      M n ((finRotate 7).symm 2)+∑ j : Fin 5,j.val*groupedQuota0411 d (A n) j 2 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(23+n)+1-(23+n+3))*7≤
    7*(23+n)+12-(23+n+3)-(23+n+1)+(0*(n*0+0)+(1*(n*0+0)+(2*(n*1+12)+(3*(n*0+0)+(4*(n*0+0))))))
  omega

private theorem delivery3 (n : ℕ) (_hu : n≤51) :
    (2*(23+n)+1-M n 3)*T 3≤7*(23+n)+12-M n 3-
      M n ((finRotate 7).symm 3)+∑ j : Fin 5,j.val*groupedQuota0411 d (A n) j 3 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(23+n)+1-(23+n+2))*6≤
    7*(23+n)+12-(23+n+2)-(23+n+3)+(0*(n*0+0)+(1*(n*0+22)+(2*(n*0+22)+(3*(n*0+0)+(4*(n*0+0))))))
  omega

private theorem delivery4 (n : ℕ) (_hu : n≤51) :
    (2*(23+n)+1-M n 4)*T 4≤7*(23+n)+12-M n 4-
      M n ((finRotate 7).symm 4)+∑ j : Fin 5,j.val*groupedQuota0411 d (A n) j 4 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(23+n)+1-(23+n+2))*7≤
    7*(23+n)+12-(23+n+2)-(23+n+2)+(0*(n*0+0)+(1*(n*0+0)+(2*(n*1+16)+(3*(n*0+0)+(4*(n*0+0))))))
  omega

private theorem delivery5 (n : ℕ) (_hu : n≤51) :
    (2*(23+n)+1-M n 5)*T 5≤7*(23+n)+12-M n 5-
      M n ((finRotate 7).symm 5)+∑ j : Fin 5,j.val*groupedQuota0411 d (A n) j 5 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(23+n)+1-(23+n+1))*8≤
    7*(23+n)+12-(23+n+1)-(23+n+2)+(0*(n*0+0)+(1*(n*0+0)+(2*(n*0+0)+(3*(n*1+24)+(4*(n*0+0))))))
  omega

private theorem delivery6 (n : ℕ) (_hu : n≤51) :
    (2*(23+n)+1-M n 6)*T 6≤7*(23+n)+12-M n 6-
      M n ((finRotate 7).symm 6)+∑ j : Fin 5,j.val*groupedQuota0411 d (A n) j 6 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(23+n)+1-(23+n+2))*8≤
    7*(23+n)+12-(23+n+2)-(23+n+1)+(0*(n*0+0)+(1*(n*1+2)+(2*(n*1+3)+(3*(n*0+19)+(4*(n*0+0))))))
  omega

theorem slot (n : ℕ) (hu : n≤51) (g : Fin 7) :
    let t := 2*(23+n)+11-(M n g+M n ((finRotate 7).symm g))
    (∑ j : Fin 5,(j.val+1)*((groupedQuota0411 d (A n) j g+t-1)/t))≤
       2*(23+n)+1-M n g := by
  dsimp only
  rw [t_exact]
  fin_cases g
  · exact slot0 n hu
  · exact slot1 n hu
  · exact slot2 n hu
  · exact slot3 n hu
  · exact slot4 n hu
  · exact slot5 n hu
  · exact slot6 n hu

theorem delivery_nat (n : ℕ) (hu : n≤51) (g : Fin 7) :
    (2*(23+n)+1-M n g)*T g≤7*(23+n)+12-M n g-
      M n ((finRotate 7).symm g)+∑ j : Fin 5,j.val*groupedQuota0411 d (A n) j g := by
  fin_cases g
  · exact delivery0 n hu
  · exact delivery1 n hu
  · exact delivery2 n hu
  · exact delivery3 n hu
  · exact delivery4 n hu
  · exact delivery5 n hu
  · exact delivery6 n hu

theorem delivery (n : ℕ) (hu : n≤51) (g : Fin 7) :
    let t := 2*(23+n)+11-(M n g+M n ((finRotate 7).symm g))
    ((((2*(23+n)+1-M n g)*t : ℕ):ℤ)-
      ((7*(23+n)+12-M n g-M n ((finRotate 7).symm g):ℕ):ℤ))≤
         ∑ j : Fin 5,(j.val*groupedQuota0411 d (A n) j g : ℕ) := by
  dsimp only
  rw [t_exact]
  have h := delivery_nat n hu g
  have hi := Int.ofNat_le.mpr h
  simp only [Nat.cast_add] at hi
  omega

theorem grouped_budget (n : ℕ) (hu : n≤51) :
    GroupedBudget0411 (2*(23+n)+1) (2*(23+n)+11) (7*(23+n)+12)
      (M n) d (A n) :=
  ⟨total n,row n,chunks n,legal n,owner_bound n,room n,full n,
    class_exact n,actual_size n,slot n hu,delivery n hu⟩

#print axioms grouped_budget
end RectangularH3.EarlyTransport46.OddSevenGroupedT5Mid230450
