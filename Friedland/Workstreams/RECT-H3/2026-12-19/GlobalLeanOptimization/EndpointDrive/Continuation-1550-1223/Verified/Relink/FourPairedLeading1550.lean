import FourCyclicCarry1338
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Exact highest-coefficient readback for the factored M0, depending
only on the real column degrees and the scaled permutation leading
matrix. Intermediate coefficients are unrestricted. -/
theorem paired_leading_read1550 {l K:ℕ}
    (M:Matrix (Fin l) (Fin l) ℂ[X]) (π:Equiv.Perm (Fin l))
    (β:Fin l→ℂ) (d:Fin l→ℕ)
    (hM:∀i j,natDegree (M i j)≤d j)
    (hLead:∀i j,(M i j).coeff (d j)=if i=π j then β j else 0)
    (g:Fin l→ℂ[X])
    (hG:∀j,g j≠0→natDegree (g j)+d j≤K) (j:Fin l) :
    ((M.mulVec g) (π j)).coeff K =
      if d j≤K then β j*(g j).coeff (K-d j) else 0 := by
  classical
  change (∑ i,M (π j) i*g i).coeff K=_
  rw [finsetSum_coeff]
  have hh (i:Fin l): (M (π j) i*g i).coeff K =
      if d i≤K then (if π j=π i then β i else 0)*(g i).coeff (K-d i) else 0 := by
    by_cases hz:g i=0
    · simp [hz]
    · have h:=hG i hz
      have hd:d i≤K := by omega
      rw [if_pos hd,←hLead]
      have he:d i+(K-d i)=K := by omega
      calc
        _ = (M (π j) i*g i).coeff (d i+(K-d i)) := by rw [he]
        _ = _ := coeff_mul_add_eq_of_natDegree_le (df:=d i) (dg:=K-d i)
          (f:=M (π j) i) (g:=g i) (hM _ _) (by omega)
  simp_rw [hh]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    have hπ:π j≠π i := fun h=>hne ((π.injective h).symm)
    simp [hπ]
  · simp

theorem paired_degree_bound1550 {l N:ℕ}
    (M:Matrix (Fin l) (Fin l) ℂ[X]) (π:Equiv.Perm (Fin l))
    (β:Fin l→ℂ) (d:Fin l→ℕ)
    (hM:∀i j,natDegree (M i j)≤d j)
    (hLead:∀i j,(M i j).coeff (d j)=if i=π j then β j else 0)
    (hβ:∀j,β j≠0) (hd:∀j,0<d j) (g:Fin l→ℂ[X])
    (hf:∀i,(M.mulVec g) i=0∨natDegree ((M.mulVec g) i)<N) :
    ∀ j,g j≠0→natDegree (g j)+d j<N := by
  classical
  intro j hj
  by_contra! hn
  let μ (i:Fin l):ℕ:=if g i=0 then 0 else natDegree (g i)+d i
  have hj' : μ j=natDegree (g j)+d j := if_neg hj
  have hpos:0<μ j := by rw [hj'];have:=hd j;omega
  obtain ⟨i,_,hMax⟩:=Finset.exists_max_image Finset.univ μ ⟨j,Finset.mem_univ j⟩
  have hi':0<μ i := lt_of_lt_of_le hpos (hMax j (Finset.mem_univ j))
  have hi:g i≠0 := by intro hz;have he:μ i=0:=if_pos hz;omega
  have hMu:μ i=natDegree (g i)+d i := if_neg hi
  have hG (x:Fin l) (hx:g x≠0):natDegree (g x)+d x≤μ i := by
    have hh:=hMax x (Finset.mem_univ x)
    simpa [μ,hx] using hh
  have hC:=paired_leading_read1550 (K:=μ i) M π β d hM hLead g hG i
  have hdi:d i≤μ i:=by omega
  rw [if_pos hdi,show μ i-d i=natDegree (g i) by omega] at hC
  have hne:((M.mulVec g) (π i)).coeff (μ i)≠0 := by
    rw [hC,coeff_natDegree]
    exact mul_ne_zero (hβ i) (leadingCoeff_ne_zero.mpr hi)
  have hNi:N≤μ i:=by have hh:=hMax j (Finset.mem_univ j);omega
  rcases hf (π i) with h0|hl
  · rw [h0,coeff_zero] at hne
    exact hne rfl
  · exact hne (coeff_eq_zero_of_natDegree_lt (by omega))

theorem paired_const_read1550 {l:ℕ} (M:Matrix (Fin l) (Fin l) ℂ[X])
    (h0:∀i j,(M i j).coeff 0=if i=j then 1 else 0)
    (g:Fin l→ℂ[X]) (i:Fin l) : ((M.mulVec g) i).coeff 0=(g i).coeff 0 := by
  classical
  change (∑j,M i j*g j).coeff 0=_
  rw [finsetSum_coeff]
  simp_rw [mul_coeff_zero,h0,ite_mul,one_mul,zero_mul]
  simp

#print axioms paired_leading_read1550
#print axioms paired_degree_bound1550
#print axioms paired_const_read1550
end
end RectangularH3.Four.V24
