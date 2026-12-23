import FourIntervalArithmetic1338
namespace RectangularH3.Four.V24
open scoped BigOperators

/-- The total touched width of the original contiguous intervals; the
last endpoint is at the end of a column, so there are at most J−1 repeats. -/
theorem interval_total_width1405 {l m k J:ℕ} (hl:0<l) (hm:0<m) (hJ:0<J)
    (hBefore:(J-1)*m<k*l) (hCover:k*l≤J*m) :
    (∑ i:Fin J,intervalWidth1338 l (i.val*m) (min ((i.val+1)*m) (k*l))) ≤ k+J-1 := by
  let a (i:ℕ):=i*m
  let b (i:ℕ):=min ((i+1)*m) (k*l)
  let W (i:ℕ):=intervalWidth1338 l (a i) (b i)
  have hsmall (i:ℕ) (hi:i<J) : a i<k*l := by
    have hh:=Nat.mul_le_mul_right m (show i≤J-1 by omega)
    exact hh.trans_lt hBefore
  have hnon (i:ℕ) (hi:i<J) : a i<b i := by
    unfold a b
    apply lt_min
    · rw [Nat.add_mul,one_mul];omega
    · exact hsmall i hi
  have hfull (i:ℕ) (hi:i+1<J) : b i=a (i+1) :=
    min_eq_left (Nat.le_of_lt (hsmall (i+1) hi))
  have hstep (i:ℕ) (hi:i+1<J) : W i+a i/l≤a (i+1)/l+1 := by
    have ha:(a i)/l≤(b i-1)/l := Nat.div_le_div_right (by have := hnon i (by omega);omega)
    have hb:(b i-1)/l≤b i/l := Nat.div_le_div_right (by omega)
    unfold W intervalWidth1338
    rw [←hfull i hi]
    omega
  have hprefix (j:ℕ) (hj:j≤J-1) : (∑ i ∈ Finset.range j,W i) ≤ a j/l+j := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have h1:=ih (by omega)
      have h2:=hstep j (by omega)
      omega
  have hlast : b (J-1)=k*l := by
    unfold b
    rw [show J-1+1=J by omega]
    exact min_eq_right hCover
  have hk:0<k := by
    by_contra! hh
    have hk0:k=0:=by omega
    rw [hk0,zero_mul] at hBefore
    omega
  have hp : k*l-1=(k-1)*l+(l-1) := by
    have he : k*l=(k-1)*l+l := by
      have hh:=congrArg (fun x:ℕ=>x*l) (show k-1+1=k by omega)
      rw [Nat.add_mul,one_mul] at hh
      exact hh.symm
    omega
  have hdiv : (k*l-1)/l=k-1 := by
    rw [hp,Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt (by omega),zero_add]
  have hwlast : W (J-1)+a (J-1)/l=k := by
    have ha : a (J-1)/l≤(b (J-1)-1)/l := Nat.div_le_div_right (by have:=hnon (J-1) (by omega);omega)
    unfold W intervalWidth1338
    rw [hlast,hdiv] at ha ⊢
    omega
  change (∑ i:Fin J,W i.val)≤k+J-1
  rw [Fin.sum_univ_eq_sum_range W,show J=(J-1)+1 by omega,Finset.sum_range_succ]
  have h:=hprefix (J-1) le_rfl
  omega

/-- When k>q*d and m=q*l+v covers all cells, v>0 and there are at least
three actual intervals. J=ceil(k*l/m) is no greater than d. -/
theorem contiguous_interval_count1405 {l q v k d:ℕ}
    (hl:0<l) (hq:0<q) (hv:v<l) (hd:3≤d)
    (hk:q*d<k) (hcap:k*l≤d*(q*l+v)) :
    0<v ∧ ∃J:ℕ,3≤J ∧ J≤d ∧
      (J-1)*(q*l+v)<k*l ∧ k*l≤J*(q*l+v) := by
  let m:=q*l+v
  have hm:0<m:=by unfold m;exact Nat.lt_of_lt_of_le (Nat.mul_pos hq hl) (Nat.le_add_right _ _)
  have hv0:0<v := by
    by_contra! hh
    have hvz:v=0:=by omega
    rw [hvz,add_zero,←Nat.mul_assoc,Nat.mul_comm d q] at hcap
    exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right hk hl)) hcap
  have hk0:0<k:=by omega
  have hkl:0<k*l:=Nat.mul_pos hk0 hl
  have h3q:3*q+1≤k := by
    have hh:=Nat.mul_le_mul_left q hd
    rw [Nat.mul_comm q 3] at hh
    omega
  have h3ql : (3*q+1)*l≤k*l := Nat.mul_le_mul_right l h3q
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at h3ql
  have hqL:l≤q*l := by
    have hh:=Nat.mul_le_mul_right l (show 1≤q by omega)
    simpa using hh
  have hTwo:2*m<k*l := by unfold m;omega
  let J:=(k*l-1)/m+1
  have hBefore:(J-1)*m<k*l := by
    unfold J
    rw [Nat.add_sub_cancel]
    exact (Nat.div_mul_le_self (k*l-1) m).trans_lt (by omega)
  have hCover:k*l≤J*m := by
    unfold J
    rw [Nat.add_mul,one_mul]
    have he:=Nat.mod_add_div (k*l-1) m
    have hr:=Nat.mod_lt (k*l-1) hm
    rw [Nat.mul_comm m ((k*l-1)/m)] at he
    omega
  have hJ:3≤J := by
    by_contra! hn
    have hmul:=Nat.mul_le_mul_right m (show J≤2 by omega)
    exact (not_le.mpr hTwo) (hCover.trans hmul)
  have hJd:J≤d := by
    unfold J
    have hpd:(k*l-1)/m<d := (Nat.div_lt_iff_lt_mul hm).mpr (by change k*l≤d*m at hcap;omega)
    omega
  exact ⟨hv0,J,hJ,hJd,hBefore,hCover⟩

#print axioms interval_total_width1405
#print axioms contiguous_interval_count1405
end RectangularH3.Four.V24
