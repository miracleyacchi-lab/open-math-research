import FourIntervalArithmetic1338
namespace RectangularH3.Four.V24
open scoped BigOperators

/-- The untruncated d₀ complete intervals in §6.159 when kl>md₀.
All actual touched columns are original Fin k labels. In the
unaligned case the sum is ≤k+J−1; in the aligned case ≤k.
The first two ordinary intervals have width ≥2 when v>0. -/
theorem underfill_width_budget1520 {l q v k J:ℕ} (hl:0<l) (hq:0<q)
    (hv:v<l) (hJ:2≤J) (hLen:J*(q*l+v)<k*l) :
    let m:=q*l+v
    let W:=fun j:Fin J=>intervalWidth1338 l (j.val*m) ((j.val+1)*m)
    (∀ j (s:Fin (W j)),j.val*m/l+s.val<k) ∧
    (∀ j,0<W j) ∧
    ((∑j,W j)≤k ∨ ((∑j,W j)≤k+J-1 ∧ ∀j,2≤W j)) := by
  dsimp only
  let m:=q*l+v
  change J*m<k*l at hLen
  let a (j:ℕ):=j*m
  let W (j:ℕ):=intervalWidth1338 l (a j) (a (j+1))
  have hm:0<m:=by unfold m;exact Nat.lt_of_lt_of_le (Nat.mul_pos hq hl) (Nat.le_add_right _ _)
  have hnon (j:ℕ):a j<a (j+1) := by simp only [a,Nat.add_mul,one_mul];omega
  have hW (j:ℕ):0<W j:=intervalWidth_pos1338 l (a j) (a (j+1))
  have hCol (j:Fin J) (s:Fin (W j.val)) : a j.val/l+s.val<k := by
    have hlast:=interval_last_column1338 (l:=l) (hnon j.val)
    change a j.val/l+(W j.val-1)=(a (j.val+1)-1)/l at hlast
    have hle:a (j.val+1)≤J*m:=Nat.mul_le_mul_right m (by omega)
    have hd:(a (j.val+1)-1)/l<k:=(Nat.div_lt_iff_lt_mul hl).mpr (by omega)
    omega
  refine ⟨hCol,fun j=>hW j.val,?_⟩
  have hStep (j:ℕ) : W j+a j/l≤a (j+1)/l+1 := by
    have ha:a j/l≤(a (j+1)-1)/l:=Nat.div_le_div_right (by have:=hnon j;omega)
    have hb:(a (j+1)-1)/l≤a (j+1)/l:=Nat.div_le_div_right (by omega)
    unfold W intervalWidth1338
    omega
  have hsum (j:ℕ) : (∑ i ∈ Finset.range j,W i)≤a j/l+j := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hh:=hStep j
      omega
  by_cases hv0:v=0
  · left
    have hAlign (j:ℕ) : W j=q := by
      have hA:a j=(j*q)*l:=by simp [a,m,hv0,Nat.mul_assoc]
      have hB:a (j+1)=((j+1)*q)*l:=by simp [a,m,hv0,Nat.mul_assoc]
      have hpos:0<(j+1)*q:=Nat.mul_pos (by omega) hq
      have hBsub:a (j+1)-1=(((j+1)*q)-1)*l+(l-1):=by
        rw [hB]
        have he:((j+1)*q)*l=(((j+1)*q)-1)*l+l:=by
          conv_lhs => rw [show (j+1)*q=((j+1)*q)-1+1 by omega]
          rw [Nat.add_mul,one_mul]
        omega
      have hAdiv:a j/l=j*q:=by rw [hA,Nat.mul_div_cancel _ hl]
      have hBdiv:(a (j+1)-1)/l=(j+1)*q-1:=by
        rw [hBsub,Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt (by omega),zero_add]
      unfold W intervalWidth1338
      rw [hAdiv,hBdiv,Nat.add_mul,one_mul]
      omega
    change (∑j:Fin J,W j.val)≤k
    simp_rw [hAlign]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change J*q≤k
    have hh : J*q<k := (Nat.mul_lt_mul_right hl).mp (by simpa [m,hv0,Nat.mul_assoc] using hLen)
    omega
  · right
    constructor
    · change (∑j:Fin J,W j.val)≤k+J-1
      rw [Fin.sum_univ_eq_sum_range W]
      have hh:=hsum J
      have hd:a J/l<k:=(Nat.div_lt_iff_lt_mul hl).mpr hLen
      omega
    · intro j
      change 2≤W j.val
      unfold W
      have he:a (j.val+1)=a j.val+q*l+v:=by simp [a,m,Nat.add_mul,Nat.add_assoc]
      rw [he]
      rcases interval_full_split_arithmetic1338 (a:=a j.val) hl hq (by omega : 0<v) hv with
        ⟨_,hN,_⟩|⟨_,_,hN,_⟩|⟨_,_,hN,_⟩ <;> omega

#print axioms underfill_width_budget1520
end RectangularH3.Four.V24
