import EarlyGroupedGate0411

namespace RectangularH3.EarlyTransport46.OddSevenGroupedT50450
open scoped BigOperators Nat
open RectangularH3.Backwards107

def U (i : Fin 7) : ℕ := (#[3,1,1,3,1,3,1] : Array ℕ)[i.val]!
def d (i : Fin 7) : Fin 4 := (#[3,1,3,3,3,3,3] : Array (Fin 4))[i.val]!
def W (i g : Fin 7) : ℕ := ((#[#[0,0,3,0,1,0,0],#[0,0,0,4,0,0,0],#[2,0,0,0,0,0,2],#[0,0,0,0,0,3,1],#[1,0,3,0,0,0,0],#[0,4,0,0,0,0,0],#[0,0,0,2,2,0,0]] : Array (Array ℕ))[i.val]!)[g.val]!
def dst (i : Fin 7) : Fin 7 := (#[2,3,0,5,0,1,3] : Array (Fin 7))[i.val]!
def M (n s : ℕ) (i : Fin 7) : ℕ := 4*n+s+U i
def A (n s : ℕ) (i g : Fin 7) : ℕ :=
  n*W i g+(if g=dst i then s+U i else 0)

def QW (j : Fin 4) (g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,0],#[0,0,0,4,0,0,0],#[0,0,0,0,0,0,0],#[3,4,6,2,3,3,3]] : Array (Array ℕ))[j.val]!)[g.val]!
def QS (j : Fin 4) (g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,0],#[0,0,0,1,0,0,0],#[0,0,0,0,0,0,0],#[2,1,1,1,0,1,0]] : Array (Array ℕ))[j.val]!)[g.val]!
def QC (j : Fin 4) (g : Fin 7) : ℕ := ((#[#[0,0,0,0,0,0,0],#[0,0,0,1,0,0,0],#[0,0,0,0,0,0,0],#[2,3,3,1,0,3,0]] : Array (Array ℕ))[j.val]!)[g.val]!
def T (g : Fin 7) : ℕ := 10-(d ((finRotate 7).symm g)).val

theorem W_rows : ∀ i, (∑ g,W i g)=4 := by decide +kernel
theorem U_total : (∑ i,U i)=13 := by decide +kernel
theorem U_bound : ∀ i,U i≤3 := by decide +kernel
theorem U_pair : ∀ i,U i+U (finRotate 7 i)=1+(d i).val := by decide +kernel
theorem dst_pos : ∀ i,0<W i (dst i) := by decide +kernel
theorem W_legal : ∀ i g,0<W i g → i≠g ∧ finRotate 7 i≠g := by decide +kernel
theorem coeff_exact : ∀ j g,
    (∑ i, if d i=j then W i g else 0)=QW j g ∧
    (∑ i : Fin 7, if d i=j ∧ g=dst i then (1:ℕ) else 0)=QS j g ∧
    (∑ i, if d i=j ∧ g=dst i then U i else 0)=QC j g := by decide +kernel
theorem quota_active : ∀ j g,
    (QW j g=0 → QS j g=0 ∧ QC j g=0) ∧
    (0<QW j g → 2*j.val+1≤T g) := by decide +kernel

theorem quota_formula (n s : ℕ) (j : Fin 4) (g : Fin 7) :
    groupedQuota0411 d (A n s) j g=n*QW j g+s*QS j g+QC j g := by
  unfold groupedQuota0411
  have term (i : Fin 7) :
      (if d i=j then A n s i g else 0)=
        n*(if d i=j then W i g else 0)+
        s*(if d i=j ∧ g=dst i then 1 else 0)+(if d i=j ∧ g=dst i then U i else 0) := by
    by_cases hD : d i=j <;> by_cases hG : g=dst i <;> simp [A,hD,hG,add_assoc]
  simp_rw [term,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [(coeff_exact j g).1,(coeff_exact j g).2.1,(coeff_exact j g).2.2]

theorem total (n s : ℕ) : (∑ i,M n s i)=7*(4*n+s)+13 := by
  simp [M,Finset.sum_add_distrib,U_total,Finset.sum_const]

theorem row (n s : ℕ) (i : Fin 7) : (∑ g,A n s i g)=M n s i := by
  unfold A
  rw [Finset.sum_add_distrib,←Finset.mul_sum,W_rows]
  rw [Nat.mul_comm n 4]
  simp [M,Finset.sum_ite_eq',add_assoc]

theorem A_support (n s : ℕ) (i g : Fin 7) (h : 0<A n s i g) : 0<W i g := by
  by_contra! hz
  have hn : W i g=0 := by omega
  have hne : g≠dst i := by
    intro he
    rw [he] at hn
    exact (Nat.ne_of_gt (dst_pos i)) hn
  simp [A,hn,hne] at h

theorem chunks {n s : ℕ} (hn : 32≤n) (i g : Fin 7) :
    A n s i g=0 ∨ (d i).val+1≤A n s i g := by
  by_cases h : A n s i g=0
  · exact Or.inl h
  right
  have hw := A_support n s i g (Nat.pos_of_ne_zero h)
  have hmul : n*1≤n*W i g := Nat.mul_le_mul_left _ (by omega)
  have hd := (d i).isLt
  unfold A
  omega

theorem legal (n s : ℕ) (i g : Fin 7) (h : 0<A n s i g) :
    i≠g ∧ finRotate 7 i≠g := W_legal i g (A_support n s i g h)

theorem owner_bound {n s : ℕ} (hn : 32≤n) (g : Fin 7) :
    M n s g≤2*(4*n+s)+1 := by
  have := U_bound g
  unfold M
  omega

theorem pair (n s : ℕ) (g : Fin 7) :
    M n s g+M n s ((finRotate 7).symm g)=
      2*(4*n+s)+1+(d ((finRotate 7).symm g)).val := by
  have h := U_pair ((finRotate 7).symm g)
  rw [Equiv.apply_symm_apply] at h
  unfold M
  omega

theorem room (n s : ℕ) (g : Fin 7) :
    M n s g+M n s ((finRotate 7).symm g)<2*(4*n+s)+11 := by
  have hd := (d ((finRotate 7).symm g)).isLt
  rw [pair]
  omega

theorem full (n s : ℕ) (g : Fin 7) :
    2*(4*n+s)+1≤M n s g+M n s ((finRotate 7).symm g) := by
  rw [pair]
  omega

theorem t_exact (n s : ℕ) (g : Fin 7) :
    2*(4*n+s)+11-(M n s g+M n s ((finRotate 7).symm g))=T g := by
  rw [pair]
  unfold T
  omega

theorem class_exact {n s : ℕ} (hn : 32≤n) (i : Fin 7) :
    2*(4*n+s)+1-M n s (finRotate 7 i)+(d i).val=M n s i := by
  have h := U_pair i
  have hb := owner_bound (s:=s) hn (finRotate 7 i)
  unfold M at *
  omega

theorem actual_size (n s : ℕ) (g : Fin 7) (j : Fin 4)
    (h : 0<groupedQuota0411 d (A n s) j g) :
    2*j.val+1≤2*(4*n+s)+11-(M n s g+M n s ((finRotate 7).symm g)) := by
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
end RectangularH3.EarlyTransport46.OddSevenGroupedT50450
