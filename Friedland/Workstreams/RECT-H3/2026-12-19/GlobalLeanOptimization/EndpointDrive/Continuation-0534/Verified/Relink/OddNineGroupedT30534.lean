import Plateau
import Mathlib.Tactic.Linarith
import EarlyGroupedGate0411

namespace RectangularH3.EarlyTransport46.OddNineGroupedT30534
open scoped BigOperators Nat
open RectangularH3.Backwards107

def U (i : Fin 9) : ℕ := (#[2,1,0,2,1,2,1,2,1] : Array ℕ)[i.val]!
def d (i : Fin 9) : Fin 3 := (#[2,0,1,2,2,2,2,2,2] : Array (Fin 3))[i.val]!
def W (i g : Fin 9) : ℕ := ((#[#[0,0,5,0,0,0,0,0,0],#[0,0,0,0,5,0,0,0,0],#[0,0,0,0,0,5,0,0,0],#[1,0,0,0,0,0,3,1,0],#[0,0,0,3,0,0,0,0,2],#[2,1,1,0,0,0,0,0,1],#[0,0,0,5,0,0,0,0,0],#[0,2,2,0,0,1,0,0,0],#[0,0,0,0,3,0,0,2,0]] : Array (Array ℕ))[i.val]!)[g.val]!
def dst (i : Fin 9) : Fin 9 := (#[2,4,5,0,3,0,3,1,4] : Array (Fin 9))[i.val]!
def M (n s : ℕ) (i : Fin 9) : ℕ := 5*n+s+U i
def A (n s : ℕ) (i g : Fin 9) : ℕ :=
  n*W i g+(if g=dst i then s+U i else 0)

def QW (j : Fin 3) (g : Fin 9) : ℕ := ((#[#[0,0,0,0,5,0,0,0,0],#[0,0,0,0,0,5,0,0,0],#[3,3,8,8,3,1,3,3,3]] : Array (Array ℕ))[j.val]!)[g.val]!
def QS (j : Fin 3) (g : Fin 9) : ℕ := ((#[#[0,0,0,0,1,0,0,0,0],#[0,0,0,0,0,1,0,0,0],#[2,1,1,2,1,0,0,0,0]] : Array (Array ℕ))[j.val]!)[g.val]!
def QC (j : Fin 3) (g : Fin 9) : ℕ := ((#[#[0,0,0,0,1,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[4,2,2,2,1,0,0,0,0]] : Array (Array ℕ))[j.val]!)[g.val]!
def T (g : Fin 9) : ℕ := 10-(d ((finRotate 9).symm g)).val

theorem W_rows : ∀ i, (∑ g,W i g)=5 := by decide +kernel
theorem U_total : (∑ i,U i)=12 := by decide +kernel
theorem U_bound : ∀ i,U i≤3 := by decide +kernel
theorem U_pair : ∀ i,U i+U (finRotate 9 i)=1+(d i).val := by decide +kernel
theorem dst_pos : ∀ i,0<W i (dst i) := by decide +kernel
theorem W_legal : ∀ i g,0<W i g → i≠g ∧ finRotate 9 i≠g := by decide +kernel
theorem coeff_exact : ∀ j g,
    (∑ i, if d i=j then W i g else 0)=QW j g ∧
    (∑ i : Fin 9, if d i=j ∧ g=dst i then (1:ℕ) else 0)=QS j g ∧
    (∑ i, if d i=j ∧ g=dst i then U i else 0)=QC j g := by decide +kernel
theorem quota_active : ∀ j g,
    (QW j g=0 → QS j g=0 ∧ QC j g=0) ∧
    (0<QW j g → 2*j.val+1≤T g) := by decide +kernel

theorem quota_formula (n s : ℕ) (j : Fin 3) (g : Fin 9) :
    groupedQuota0411 d (A n s) j g=n*QW j g+s*QS j g+QC j g := by
  unfold groupedQuota0411
  have term (i : Fin 9) :
      (if d i=j then A n s i g else 0)=
        n*(if d i=j then W i g else 0)+
        s*(if d i=j ∧ g=dst i then 1 else 0)+(if d i=j ∧ g=dst i then U i else 0) := by
    by_cases hD : d i=j <;> by_cases hG : g=dst i <;> simp [A,hD,hG,add_assoc]
  simp_rw [term,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [(coeff_exact j g).1,(coeff_exact j g).2.1,(coeff_exact j g).2.2]

theorem total (n s : ℕ) : (∑ i,M n s i)=9*(5*n+s)+12 := by
  simp [M,Finset.sum_add_distrib,U_total,Finset.sum_const]

theorem row (n s : ℕ) (i : Fin 9) : (∑ g,A n s i g)=M n s i := by
  unfold A
  rw [Finset.sum_add_distrib,←Finset.mul_sum,W_rows]
  rw [Nat.mul_comm n 5]
  simp [M,Finset.sum_ite_eq',add_assoc]

theorem A_support (n s : ℕ) (i g : Fin 9) (h : 0<A n s i g) : 0<W i g := by
  by_contra! hz
  have hn : W i g=0 := by omega
  have hne : g≠dst i := by
    intro he
    rw [he] at hn
    exact (Nat.ne_of_gt (dst_pos i)) hn
  simp [A,hn,hne] at h

theorem chunks {n s : ℕ} (hn : 22≤n) (i g : Fin 9) :
    A n s i g=0 ∨ (d i).val+1≤A n s i g := by
  by_cases h : A n s i g=0
  · exact Or.inl h
  right
  have hw := A_support n s i g (Nat.pos_of_ne_zero h)
  have hmul : n*1≤n*W i g := Nat.mul_le_mul_left _ (by omega)
  have hd := (d i).isLt
  unfold A
  omega

theorem legal (n s : ℕ) (i g : Fin 9) (h : 0<A n s i g) :
    i≠g ∧ finRotate 9 i≠g := W_legal i g (A_support n s i g h)

theorem owner_bound {n s : ℕ} (hn : 22≤n) (g : Fin 9) :
    M n s g≤2*(5*n+s)+1 := by
  have := U_bound g
  unfold M
  omega

theorem pair (n s : ℕ) (g : Fin 9) :
    M n s g+M n s ((finRotate 9).symm g)=
      2*(5*n+s)+1+(d ((finRotate 9).symm g)).val := by
  have h := U_pair ((finRotate 9).symm g)
  rw [Equiv.apply_symm_apply] at h
  unfold M
  omega

theorem room (n s : ℕ) (g : Fin 9) :
    M n s g+M n s ((finRotate 9).symm g)<2*(5*n+s)+11 := by
  have hd := (d ((finRotate 9).symm g)).isLt
  rw [pair]
  omega

theorem full (n s : ℕ) (g : Fin 9) :
    2*(5*n+s)+1≤M n s g+M n s ((finRotate 9).symm g) := by
  rw [pair]
  omega

theorem t_exact (n s : ℕ) (g : Fin 9) :
    2*(5*n+s)+11-(M n s g+M n s ((finRotate 9).symm g))=T g := by
  rw [pair]
  unfold T
  omega

theorem class_exact {n s : ℕ} (hn : 22≤n) (i : Fin 9) :
    2*(5*n+s)+1-M n s (finRotate 9 i)+(d i).val=M n s i := by
  have h := U_pair i
  have hb := owner_bound (s:=s) hn (finRotate 9 i)
  unfold M at *
  omega

theorem actual_size (n s : ℕ) (g : Fin 9) (j : Fin 3)
    (h : 0<groupedQuota0411 d (A n s) j g) :
    2*j.val+1≤2*(5*n+s)+11-(M n s g+M n s ((finRotate 9).symm g)) := by
  rw [t_exact]
  apply (quota_active j g).2
  by_contra! hz
  have hz' : QW j g=0 := by omega
  obtain ⟨hs,hc⟩ := (quota_active j g).1 hz'
  rw [quota_formula,hz',hs,hc] at h
  simp at h

#print axioms quota_formula
#print axioms class_exact
#print axioms actual_size
end RectangularH3.EarlyTransport46.OddNineGroupedT30534

namespace RectangularH3.EarlyTransport46.OddNineGroupedT30534
open scoped BigOperators Nat
open RectangularH3.Backwards107

private theorem slot0 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 0+T 0-1)/T 0))≤
      2*(5*n+s)+1-M n s 0 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+8-1)/8)+(2*((n*0+s*0+0+8-1)/8)+(3*((n*3+s*2+4+8-1)/8)))≤2*(5*n+s)+1-(5*n+s+2)
  omega

private theorem slot1 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 1+T 1-1)/T 1))≤
      2*(5*n+s)+1-M n s 1 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+8-1)/8)+(2*((n*0+s*0+0+8-1)/8)+(3*((n*3+s*1+2+8-1)/8)))≤2*(5*n+s)+1-(5*n+s+1)
  omega

private theorem slot2 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 2+T 2-1)/T 2))≤
      2*(5*n+s)+1-M n s 2 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+10-1)/10)+(2*((n*0+s*0+0+10-1)/10)+(3*((n*8+s*1+2+10-1)/10)))≤2*(5*n+s)+1-(5*n+s+0)
  omega

private theorem slot3 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 3+T 3-1)/T 3))≤
      2*(5*n+s)+1-M n s 3 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+9-1)/9)+(2*((n*0+s*0+0+9-1)/9)+(3*((n*8+s*2+2+9-1)/9)))≤2*(5*n+s)+1-(5*n+s+2)
  omega

private theorem slot4 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 4+T 4-1)/T 4))≤
      2*(5*n+s)+1-M n s 4 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*5+s*1+1+8-1)/8)+(2*((n*0+s*0+0+8-1)/8)+(3*((n*3+s*1+1+8-1)/8)))≤2*(5*n+s)+1-(5*n+s+1)
  omega

private theorem slot5 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 5+T 5-1)/T 5))≤
      2*(5*n+s)+1-M n s 5 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+8-1)/8)+(2*((n*5+s*1+0+8-1)/8)+(3*((n*1+s*0+0+8-1)/8)))≤2*(5*n+s)+1-(5*n+s+2)
  omega

private theorem slot6 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 6+T 6-1)/T 6))≤
      2*(5*n+s)+1-M n s 6 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+8-1)/8)+(2*((n*0+s*0+0+8-1)/8)+(3*((n*3+s*0+0+8-1)/8)))≤2*(5*n+s)+1-(5*n+s+1)
  omega

private theorem slot7 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 7+T 7-1)/T 7))≤
      2*(5*n+s)+1-M n s 7 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+8-1)/8)+(2*((n*0+s*0+0+8-1)/8)+(3*((n*3+s*0+0+8-1)/8)))≤2*(5*n+s)+1-(5*n+s+2)
  omega

private theorem slot8 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j 8+T 8-1)/T 8))≤
      2*(5*n+s)+1-M n s 8 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 1*((n*0+s*0+0+8-1)/8)+(2*((n*0+s*0+0+8-1)/8)+(3*((n*3+s*0+0+8-1)/8)))≤2*(5*n+s)+1-(5*n+s+1)
  omega

private theorem delivery0 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 0)*T 0≤9*(5*n+s)+12-M n s 0-
      M n s ((finRotate 9).symm 0)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 0 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+2))*8≤
    9*(5*n+s)+12-(5*n+s+2)-(5*n+s+1)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*3+s*2+4))))
  omega

private theorem delivery1 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 1)*T 1≤9*(5*n+s)+12-M n s 1-
      M n s ((finRotate 9).symm 1)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 1 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+1))*8≤
    9*(5*n+s)+12-(5*n+s+1)-(5*n+s+2)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*3+s*1+2))))
  omega

private theorem delivery2 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 2)*T 2≤9*(5*n+s)+12-M n s 2-
      M n s ((finRotate 9).symm 2)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 2 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+0))*10≤
    9*(5*n+s)+12-(5*n+s+0)-(5*n+s+1)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*8+s*1+2))))
  omega

private theorem delivery3 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 3)*T 3≤9*(5*n+s)+12-M n s 3-
      M n s ((finRotate 9).symm 3)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 3 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+2))*9≤
    9*(5*n+s)+12-(5*n+s+2)-(5*n+s+0)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*8+s*2+2))))
  omega

private theorem delivery4 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 4)*T 4≤9*(5*n+s)+12-M n s 4-
      M n s ((finRotate 9).symm 4)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 4 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+1))*8≤
    9*(5*n+s)+12-(5*n+s+1)-(5*n+s+2)+(0*(n*5+s*1+1)+(1*(n*0+s*0+0)+(2*(n*3+s*1+1))))
  omega

private theorem delivery5 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 5)*T 5≤9*(5*n+s)+12-M n s 5-
      M n s ((finRotate 9).symm 5)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 5 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+2))*8≤
    9*(5*n+s)+12-(5*n+s+2)-(5*n+s+1)+(0*(n*0+s*0+0)+(1*(n*5+s*1+0)+(2*(n*1+s*0+0))))
  omega

private theorem delivery6 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 6)*T 6≤9*(5*n+s)+12-M n s 6-
      M n s ((finRotate 9).symm 6)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 6 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+1))*8≤
    9*(5*n+s)+12-(5*n+s+1)-(5*n+s+2)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*3+s*0+0))))
  omega

private theorem delivery7 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 7)*T 7≤9*(5*n+s)+12-M n s 7-
      M n s ((finRotate 9).symm 7)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 7 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+2))*8≤
    9*(5*n+s)+12-(5*n+s+2)-(5*n+s+1)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*3+s*0+0))))
  omega

private theorem delivery8 (n s : ℕ) (_hn : 22≤n) (_hs : s<5) :
    (2*(5*n+s)+1-M n s 8)*T 8≤9*(5*n+s)+12-M n s 8-
      M n s ((finRotate 9).symm 8)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j 8 := by
  simp_rw [quota_formula]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (2*(5*n+s)+1-(5*n+s+1))*8≤
    9*(5*n+s)+12-(5*n+s+1)-(5*n+s+2)+(0*(n*0+s*0+0)+(1*(n*0+s*0+0)+(2*(n*3+s*0+0))))
  omega


theorem slot (n s : ℕ) (hn : 22≤n) (hs : s<5) (g : Fin 9) :
    let t := 2*(5*n+s)+11-(M n s g+M n s ((finRotate 9).symm g))
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 d (A n s) j g+t-1)/t))≤
      2*(5*n+s)+1-M n s g := by
  dsimp only
  rw [t_exact]
  fin_cases g
  · exact slot0 n s hn hs
  · exact slot1 n s hn hs
  · exact slot2 n s hn hs
  · exact slot3 n s hn hs
  · exact slot4 n s hn hs
  · exact slot5 n s hn hs
  · exact slot6 n s hn hs
  · exact slot7 n s hn hs
  · exact slot8 n s hn hs

theorem delivery_nat (n s : ℕ) (hn : 22≤n) (hs : s<5) (g : Fin 9) :
    (2*(5*n+s)+1-M n s g)*T g≤9*(5*n+s)+12-M n s g-
      M n s ((finRotate 9).symm g)+∑ j : Fin 3,j.val*groupedQuota0411 d (A n s) j g := by
  fin_cases g
  · exact delivery0 n s hn hs
  · exact delivery1 n s hn hs
  · exact delivery2 n s hn hs
  · exact delivery3 n s hn hs
  · exact delivery4 n s hn hs
  · exact delivery5 n s hn hs
  · exact delivery6 n s hn hs
  · exact delivery7 n s hn hs
  · exact delivery8 n s hn hs

theorem delivery (n s : ℕ) (hn : 22≤n) (hs : s<5) (g : Fin 9) :
    let t := 2*(5*n+s)+11-(M n s g+M n s ((finRotate 9).symm g))
    ((((2*(5*n+s)+1-M n s g)*t : ℕ):ℤ)-
      ((9*(5*n+s)+12-M n s g-M n s ((finRotate 9).symm g):ℕ):ℤ))≤
         ∑ j : Fin 3,(j.val*groupedQuota0411 d (A n s) j g : ℕ) := by
  dsimp only
  rw [t_exact]
  have h := delivery_nat n s hn hs g
  have hi := Int.ofNat_le.mpr h
  simp only [Nat.cast_add] at hi
  omega

theorem grouped_budget (n s : ℕ) (hn : 22≤n) (hs : s<5) :
    GroupedBudget0411 (2*(5*n+s)+1) (2*(5*n+s)+11) (9*(5*n+s)+12)
      (M n s) d (A n s) :=
  ⟨total n s,row n s,chunks hn,legal n s,owner_bound hn,room n s,full n s,
    class_exact hn,actual_size n s,slot n s hn hs,delivery n s hn hs⟩

#print axioms grouped_budget
end RectangularH3.EarlyTransport46.OddNineGroupedT30534

namespace RectangularH3.EarlyTransport46
open scoped Nat
open RectangularH3.Backwards107

theorem expected_odd_nine_t3_0534 {m : ℕ} (hm : 111≤m) :
    expected 9 (2*m+1) (2*m+11)=9*m+12 := by
  unfold expected
  rw [show 9+(2*m+1)+(2*m+11)-2=4*m+19 by omega]
  apply (ceil_eq_iff (show 0<4*m+19 by omega) (show 0<9*m+12 by omega)).mpr
  rw [show 9*m+12-1=9*m+11 by omega]
  constructor <;> nlinarith only [hm]

theorem grouped_hit_odd_nine_t3_0534 {m : ℕ} (hm : 111≤m) :
    activeGroupedHit0411 9 (2*m+1) (2*m+11) := by
  let n := m/5
  let s := m%5
  have hn : 22≤n := by dsimp [n];omega
  have hs : s<5 := by dsimp [s];omega
  have he : 5*n+s=m := by dsimp [n,s];omega
  have h := OddNineGroupedT30534.grouped_budget n s hn hs
  rw [he] at h
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [expected_odd_nine_t3_0534 hm]
  exact ⟨OddNineGroupedT30534.M n s,3,OddNineGroupedT30534.d,OddNineGroupedT30534.A n s,h⟩

theorem grid_odd_nine_t3_0534 {m : ℕ} (hm : 111≤m) :
    GridSpan 9 (2*m+1) (2*m+11) (expected 9 (2*m+1) (2*m+11)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_nine_t3_0534 hm)

#print axioms grouped_hit_odd_nine_t3_0534
#print axioms grid_odd_nine_t3_0534
end RectangularH3.EarlyTransport46
