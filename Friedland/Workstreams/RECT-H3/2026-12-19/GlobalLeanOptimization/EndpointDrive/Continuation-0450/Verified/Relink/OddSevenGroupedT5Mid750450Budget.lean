import OddSevenGroupedT5Mid230450Budget
import Plateau
import Mathlib.Tactic.Linarith
import EarlyGroupedGate0411

namespace RectangularH3.EarlyTransport46.OddSevenGroupedT5Mid750450
open scoped BigOperators Nat
open RectangularH3.Backwards107

def U (i : Fin 7) : ℕ := (#[1,1,2,2,2,2,2] : Array ℕ)[i.val]!
def d (i : Fin 7) : Fin 4 := (#[1,2,3,3,3,3,2] : Array (Fin 4))[i.val]!
def W (i g : Fin 7) : ℕ := ((#[#[0,0,1,0,0,0,1],#[0,0,0,2,0,0,0],#[0,2,0,0,0,0,0],#[0,0,0,0,0,0,1],#[2,0,0,0,0,0,0],#[0,0,0,0,1,0,0],#[0,0,1,0,0,1,0]] : Array (Array ℕ))[i.val]!)[g.val]!
def WN (i g : Fin 7) : ℕ := ((#[#[0,0,0,0,1,0,0],#[0,0,0,0,0,0,1],#[1,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,1,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,1,0,0,0]] : Array (Array ℕ))[i.val]!)[g.val]!
def C (i g : Fin 7) : ℕ := ((#[#[0,0,3,7,55,8,3],#[6,0,0,3,0,7,60],#[56,4,0,0,17,0,0],#[0,0,38,0,0,35,4],#[12,56,5,4,0,0,0],#[0,54,18,0,5,0,0],#[0,0,11,55,7,4,0]] : Array (Array ℕ))[i.val]!)[g.val]!
def M (n : ℕ) (i : Fin 7) : ℕ := 75+n+U i
def A (n : ℕ) (i g : Fin 7) : ℕ := n*W i g+C i g-n*WN i g
def QW (j : Fin 4) (g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,0],#[0,0,1,0,0,0,1],#[0,0,1,2,0,1,0],#[2,2,0,0,1,0,1]] : Array (Array ℕ))[j.val]!)[g.val]!
def QN (j : Fin 4) (g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,0],#[0,0,0,0,1,0,0],#[0,0,0,1,0,0,1],#[1,1,0,0,0,0,0]] : Array (Array ℕ))[j.val]!)[g.val]!
def QC (j : Fin 4) (g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,0],#[0,0,3,7,55,8,3],#[6,0,11,58,7,11,60],#[68,114,61,4,22,35,4]] : Array (Array ℕ))[j.val]!)[g.val]!
def T (g : Fin 7) : ℕ := 10-(d ((finRotate 7).symm g)).val

theorem W_rows : ∀ i, (∑ g,W i g)=(∑ g,WN i g)+1 := by decide +kernel
theorem C_rows : ∀ i, (∑ g,C i g)=75+U i := by decide +kernel
theorem U_total : (∑ i,U i)=12 := by decide +kernel
theorem U_bound : ∀ i,U i≤2 := by decide +kernel
theorem U_pair : ∀ i,U i+U (finRotate 7 i)=1+(d i).val := by decide +kernel
theorem edge : ∀ i g,(0<W i g ∨ 0<C i g) →
    (52*WN i g+(d i).val+1≤C i g) ∧ (i≠g ∧ finRotate 7 i≠g) := by decide +kernel
theorem sub_bound : ∀ i g,52*WN i g≤C i g := by decide +kernel
theorem coeff_exact : ∀ j g,
    (∑ i, if d i=j then W i g else 0)=QW j g ∧
    (∑ i, if d i=j then WN i g else 0)=QN j g ∧
    (∑ i, if d i=j then C i g else 0)=QC j g := by decide +kernel
theorem quota_active : ∀ j g,
    (0<QW j g ∨ 0<QC j g) → 2*j.val+1≤T g := by decide +kernel

theorem A_balance (n : ℕ) (hu : n≤52) (i g : Fin 7) :
    A n i g+n*WN i g=n*W i g+C i g := by
  have h := sub_bound i g
  have hmul := Nat.mul_le_mul_right (WN i g) hu
  unfold A
  omega

theorem quota_formula (n : ℕ) (hu : n≤52) (j : Fin 4) (g : Fin 7) :
    groupedQuota0411 d (A n) j g=n*QW j g+QC j g-n*QN j g := by
  unfold groupedQuota0411
  have term (i : Fin 7) :
      (if d i=j then A n i g else 0)+n*(if d i=j then WN i g else 0)=
        n*(if d i=j then W i g else 0)+(if d i=j then C i g else 0) := by
    by_cases hD : d i=j
    · simpa [hD] using A_balance n hu i g
    · simp [hD]
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 7))=Finset.univ) (fun i _ => term i)
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [(coeff_exact j g).1,(coeff_exact j g).2.1,(coeff_exact j g).2.2] at h
  omega

theorem total (n : ℕ) : (∑ i,M n i)=7*(75+n)+12 := by
  simp [M,Finset.sum_add_distrib,U_total,Finset.sum_const]

theorem row (n : ℕ) (hu : n≤52) (i : Fin 7) : (∑ g,A n i g)=M n i := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 7))=Finset.univ)
    (fun g _ => A_balance n hu i g)
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [W_rows,C_rows,Nat.mul_add,Nat.mul_one] at h
  unfold M
  omega

theorem A_support (n : ℕ) (i g : Fin 7) (h : 0<A n i g) : 0<W i g ∨ 0<C i g := by
  by_contra! hz
  have hw : W i g=0 := by omega
  have hc : C i g=0 := by omega
  simp [A,hw,hc] at h

theorem chunks (n : ℕ) (hu : n≤52) (i g : Fin 7) :
    A n i g=0 ∨ (d i).val+1≤A n i g := by
  by_cases h : A n i g=0
  · exact Or.inl h
  right
  have hC := (edge i g (A_support n i g (Nat.pos_of_ne_zero h))).1
  have hmul := Nat.mul_le_mul_right (WN i g) hu
  unfold A
  omega

theorem legal (n : ℕ) (i g : Fin 7) (h : 0<A n i g) :
    i≠g ∧ finRotate 7 i≠g := (edge i g (A_support n i g h)).2

theorem owner_bound (n : ℕ) (g : Fin 7) :
    M n g≤2*(75+n)+1 := by
  have := U_bound g
  unfold M
  omega

theorem pair (n : ℕ) (g : Fin 7) :
    M n g+M n ((finRotate 7).symm g)=
      2*(75+n)+1+(d ((finRotate 7).symm g)).val := by
  have h := U_pair ((finRotate 7).symm g)
  rw [Equiv.apply_symm_apply] at h
  unfold M
  omega

theorem room (n : ℕ) (g : Fin 7) : M n g+M n ((finRotate 7).symm g)<2*(75+n)+11 := by
  have hd := (d ((finRotate 7).symm g)).isLt
  rw [pair]
  omega

theorem full (n : ℕ) (g : Fin 7) :
    2*(75+n)+1≤M n g+M n ((finRotate 7).symm g) := by
  rw [pair]
  omega

theorem t_exact (n : ℕ) (g : Fin 7) :
    2*(75+n)+11-(M n g+M n ((finRotate 7).symm g))=T g := by
  rw [pair]
  unfold T
  omega

theorem class_exact (n : ℕ) (i : Fin 7) :
    2*(75+n)+1-M n (finRotate 7 i)+(d i).val=M n i := by
  have h := U_pair i
  have hb := owner_bound n (finRotate 7 i)
  unfold M at *
  omega

theorem actual_size (n : ℕ) (hu : n≤52) (g : Fin 7) (j : Fin 4)
    (h : 0<groupedQuota0411 d (A n) j g) :
    2*j.val+1≤2*(75+n)+11-(M n g+M n ((finRotate 7).symm g)) := by
  rw [t_exact]
  apply quota_active j g
  by_contra! hz
  have hw : QW j g=0 := by omega
  have hc : QC j g=0 := by omega
  rw [quota_formula n hu,hw,hc] at h
  simp at h

#print axioms quota_formula
#print axioms class_exact
#print axioms actual_size
end RectangularH3.EarlyTransport46.OddSevenGroupedT5Mid750450


namespace RectangularH3.EarlyTransport46.OddSevenGroupedT5Mid750450
open scoped BigOperators Nat
open RectangularH3.Backwards107

private theorem slot0 (n : ℕ) (_hu : n≤52) :
    (∑ j : Fin 4,(j.val+1)*((groupedQuota0411 d (A n) j 0+T 0-1)/T 0))≤
      2*(75+n)+1-M n 0 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*(((n*0+0-n*0)+8-1)/8)+(2*(((n*0+0-n*0)+8-1)/8)+(3*(((n*0+6-n*0)+8-1)/8)+(4*(((n*2+68-n*1)+8-1)/8))))≤2*(75+n)+1-(75+n+1)
  omega

private theorem slot1 (n : ℕ) (_hu : n≤52) :
    (∑ j : Fin 4,(j.val+1)*((groupedQuota0411 d (A n) j 1+T 1-1)/T 1))≤
      2*(75+n)+1-M n 1 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*(((n*0+0-n*0)+9-1)/9)+(2*(((n*0+0-n*0)+9-1)/9)+(3*(((n*0+0-n*0)+9-1)/9)+(4*(((n*2+114-n*1)+9-1)/9))))≤2*(75+n)+1-(75+n+1)
  omega

private theorem slot2 (n : ℕ) (_hu : n≤52) :
    (∑ j : Fin 4,(j.val+1)*((groupedQuota0411 d (A n) j 2+T 2-1)/T 2))≤
      2*(75+n)+1-M n 2 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*(((n*0+0-n*0)+8-1)/8)+(2*(((n*1+3-n*0)+8-1)/8)+(3*(((n*1+11-n*0)+8-1)/8)+(4*(((n*0+61-n*0)+8-1)/8))))≤2*(75+n)+1-(75+n+2)
  omega

private theorem slot3 (n : ℕ) (_hu : n≤52) :
    (∑ j : Fin 4,(j.val+1)*((groupedQuota0411 d (A n) j 3+T 3-1)/T 3))≤
      2*(75+n)+1-M n 3 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*(((n*0+0-n*0)+7-1)/7)+(2*(((n*0+7-n*0)+7-1)/7)+(3*(((n*2+58-n*1)+7-1)/7)+(4*(((n*0+4-n*0)+7-1)/7))))≤2*(75+n)+1-(75+n+2)
  omega

private theorem slot4 (n : ℕ) (_hu : n≤52) :
    (∑ j : Fin 4,(j.val+1)*((groupedQuota0411 d (A n) j 4+T 4-1)/T 4))≤
      2*(75+n)+1-M n 4 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*(((n*0+0-n*0)+7-1)/7)+(2*(((n*0+55-n*1)+7-1)/7)+(3*(((n*0+7-n*0)+7-1)/7)+(4*(((n*1+22-n*0)+7-1)/7))))≤2*(75+n)+1-(75+n+2)
  omega

private theorem slot5 (n : ℕ) (_hu : n≤52) :
    (∑ j : Fin 4,(j.val+1)*((groupedQuota0411 d (A n) j 5+T 5-1)/T 5))≤
      2*(75+n)+1-M n 5 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*(((n*0+0-n*0)+7-1)/7)+(2*(((n*0+8-n*0)+7-1)/7)+(3*(((n*1+11-n*0)+7-1)/7)+(4*(((n*0+35-n*0)+7-1)/7))))≤2*(75+n)+1-(75+n+2)
  omega

private theorem slot6 (n : ℕ) (_hu : n≤52) :
    (∑ j : Fin 4,(j.val+1)*((groupedQuota0411 d (A n) j 6+T 6-1)/T 6))≤
      2*(75+n)+1-M n 6 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1*(((n*0+0-n*0)+7-1)/7)+(2*(((n*1+3-n*0)+7-1)/7)+(3*(((n*0+60-n*1)+7-1)/7)+(4*(((n*1+4-n*0)+7-1)/7))))≤2*(75+n)+1-(75+n+2)
  omega

private theorem delivery0 (n : ℕ) (_hu : n≤52) :
    (2*(75+n)+1-M n 0)*T 0≤7*(75+n)+12-M n 0-
      M n ((finRotate 7).symm 0)+∑ j : Fin 4,j.val*groupedQuota0411 d (A n) j 0 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(75+n)+1-(75+n+1))*8≤
    7*(75+n)+12-(75+n+1)-(75+n+2)+(0*((n*0+0-n*0))+(1*((n*0+0-n*0))+(2*((n*0+6-n*0))+(3*((n*2+68-n*1))))))
  omega

private theorem delivery1 (n : ℕ) (_hu : n≤52) :
    (2*(75+n)+1-M n 1)*T 1≤7*(75+n)+12-M n 1-
      M n ((finRotate 7).symm 1)+∑ j : Fin 4,j.val*groupedQuota0411 d (A n) j 1 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(75+n)+1-(75+n+1))*9≤
    7*(75+n)+12-(75+n+1)-(75+n+1)+(0*((n*0+0-n*0))+(1*((n*0+0-n*0))+(2*((n*0+0-n*0))+(3*((n*2+114-n*1))))))
  omega

private theorem delivery2 (n : ℕ) (_hu : n≤52) :
    (2*(75+n)+1-M n 2)*T 2≤7*(75+n)+12-M n 2-
      M n ((finRotate 7).symm 2)+∑ j : Fin 4,j.val*groupedQuota0411 d (A n) j 2 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(75+n)+1-(75+n+2))*8≤
    7*(75+n)+12-(75+n+2)-(75+n+1)+(0*((n*0+0-n*0))+(1*((n*1+3-n*0))+(2*((n*1+11-n*0))+(3*((n*0+61-n*0))))))
  omega

private theorem delivery3 (n : ℕ) (_hu : n≤52) :
    (2*(75+n)+1-M n 3)*T 3≤7*(75+n)+12-M n 3-
      M n ((finRotate 7).symm 3)+∑ j : Fin 4,j.val*groupedQuota0411 d (A n) j 3 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(75+n)+1-(75+n+2))*7≤
    7*(75+n)+12-(75+n+2)-(75+n+2)+(0*((n*0+0-n*0))+(1*((n*0+7-n*0))+(2*((n*2+58-n*1))+(3*((n*0+4-n*0))))))
  omega

private theorem delivery4 (n : ℕ) (_hu : n≤52) :
    (2*(75+n)+1-M n 4)*T 4≤7*(75+n)+12-M n 4-
      M n ((finRotate 7).symm 4)+∑ j : Fin 4,j.val*groupedQuota0411 d (A n) j 4 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(75+n)+1-(75+n+2))*7≤
    7*(75+n)+12-(75+n+2)-(75+n+2)+(0*((n*0+0-n*0))+(1*((n*0+55-n*1))+(2*((n*0+7-n*0))+(3*((n*1+22-n*0))))))
  omega

private theorem delivery5 (n : ℕ) (_hu : n≤52) :
    (2*(75+n)+1-M n 5)*T 5≤7*(75+n)+12-M n 5-
      M n ((finRotate 7).symm 5)+∑ j : Fin 4,j.val*groupedQuota0411 d (A n) j 5 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(75+n)+1-(75+n+2))*7≤
    7*(75+n)+12-(75+n+2)-(75+n+2)+(0*((n*0+0-n*0))+(1*((n*0+8-n*0))+(2*((n*1+11-n*0))+(3*((n*0+35-n*0))))))
  omega

private theorem delivery6 (n : ℕ) (_hu : n≤52) :
    (2*(75+n)+1-M n 6)*T 6≤7*(75+n)+12-M n 6-
      M n ((finRotate 7).symm 6)+∑ j : Fin 4,j.val*groupedQuota0411 d (A n) j 6 := by
  simp_rw [quota_formula n _hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (2*(75+n)+1-(75+n+2))*7≤
    7*(75+n)+12-(75+n+2)-(75+n+2)+(0*((n*0+0-n*0))+(1*((n*1+3-n*0))+(2*((n*0+60-n*1))+(3*((n*1+4-n*0))))))
  omega

theorem slot (n : ℕ) (hu : n≤52) (g : Fin 7) :
    let t := 2*(75+n)+11-(M n g+M n ((finRotate 7).symm g))
    (∑ j : Fin 4,(j.val+1)*((groupedQuota0411 d (A n) j g+t-1)/t))≤
       2*(75+n)+1-M n g := by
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

theorem delivery_nat (n : ℕ) (hu : n≤52) (g : Fin 7) :
    (2*(75+n)+1-M n g)*T g≤7*(75+n)+12-M n g-
      M n ((finRotate 7).symm g)+∑ j : Fin 4,j.val*groupedQuota0411 d (A n) j g := by
  fin_cases g
  · exact delivery0 n hu
  · exact delivery1 n hu
  · exact delivery2 n hu
  · exact delivery3 n hu
  · exact delivery4 n hu
  · exact delivery5 n hu
  · exact delivery6 n hu

theorem delivery (n : ℕ) (hu : n≤52) (g : Fin 7) :
    let t := 2*(75+n)+11-(M n g+M n ((finRotate 7).symm g))
    ((((2*(75+n)+1-M n g)*t : ℕ):ℤ)-
      ((7*(75+n)+12-M n g-M n ((finRotate 7).symm g):ℕ):ℤ))≤
         ∑ j : Fin 4,(j.val*groupedQuota0411 d (A n) j g : ℕ) := by
  dsimp only
  rw [t_exact]
  have h := delivery_nat n hu g
  have hi := Int.ofNat_le.mpr h
  simp only [Nat.cast_add] at hi
  omega

theorem grouped_budget (n : ℕ) (hu : n≤52) :
    GroupedBudget0411 (2*(75+n)+1) (2*(75+n)+11) (7*(75+n)+12)
      (M n) d (A n) :=
  ⟨total n,row n hu,chunks n hu,legal n,owner_bound n,room n,full n,
    class_exact n,actual_size n hu,slot n hu,delivery n hu⟩

#print axioms grouped_budget
end RectangularH3.EarlyTransport46.OddSevenGroupedT5Mid750450


namespace RectangularH3.EarlyTransport46
open scoped Nat
open RectangularH3.Backwards107

theorem expected_odd_seven_t5_mid0450 {m : ℕ} (hm : 23≤m) (hu : m≤127) :
    expected 7 (2*m+1) (2*m+11)=7*m+12 := by
  unfold expected
  rw [show 7+(2*m+1)+(2*m+11)-2=4*m+17 by omega]
  apply (ceil_eq_iff (show 0<4*m+17 by omega) (show 0<7*m+12 by omega)).mpr
  rw [show 7*m+12-1=7*m+11 by omega]
  constructor <;> nlinarith only [hm,hu]

theorem grouped_hit_odd_seven_t5_mid0450 {m : ℕ} (hm : 23≤m) (hu : m≤74) :
    activeGroupedHit0411 7 (2*m+1) (2*m+11) := by
  let n := m-23
  have hn : n≤51 := by dsimp [n];omega
  have he : 23+n=m := by dsimp [n];omega
  have h := OddSevenGroupedT5Mid230450.grouped_budget n hn
  rw [he] at h
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [expected_odd_seven_t5_mid0450 hm (by omega)]
  exact ⟨OddSevenGroupedT5Mid230450.M n,5,OddSevenGroupedT5Mid230450.d,
    OddSevenGroupedT5Mid230450.A n,h⟩

theorem grid_odd_seven_t5_mid0450 {m : ℕ} (hm : 23≤m) (hu : m≤74) :
    GridSpan 7 (2*m+1) (2*m+11) (expected 7 (2*m+1) (2*m+11)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_seven_t5_mid0450 hm hu)

#print axioms expected_odd_seven_t5_mid0450
#print axioms grouped_hit_odd_seven_t5_mid0450
#print axioms grid_odd_seven_t5_mid0450
end RectangularH3.EarlyTransport46


namespace RectangularH3.EarlyTransport46
open scoped Nat
open RectangularH3.Backwards107

theorem grouped_hit_odd_seven_t5_high_mid0450 {m : ℕ} (hm : 75≤m) (hu : m≤127) :
    activeGroupedHit0411 7 (2*m+1) (2*m+11) := by
  let n := m-75
  have hn : n≤52 := by dsimp [n];omega
  have he : 75+n=m := by dsimp [n];omega
  have h := OddSevenGroupedT5Mid750450.grouped_budget n hn
  rw [he] at h
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [expected_odd_seven_t5_mid0450 (by omega) hu]
  exact ⟨OddSevenGroupedT5Mid750450.M n,4,OddSevenGroupedT5Mid750450.d,
    OddSevenGroupedT5Mid750450.A n,h⟩

theorem grid_odd_seven_t5_high_mid0450 {m : ℕ} (hm : 75≤m) (hu : m≤127) :
    GridSpan 7 (2*m+1) (2*m+11) (expected 7 (2*m+1) (2*m+11)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_seven_t5_high_mid0450 hm hu)

#print axioms grouped_hit_odd_seven_t5_high_mid0450
#print axioms grid_odd_seven_t5_high_mid0450
end RectangularH3.EarlyTransport46
