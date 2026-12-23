import FourIntervalCoefficients1338
import FourContiguousBudget1405
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- The exact contiguous check roster, with the real repeated cut-column
label and zero-width padding to d rows. The first two rows are complete
intervals and have width at least two, as required for §6.14 ordinary rows. -/
theorem contiguous_schedule_from_test1405 {l q v k d J:ℕ}
    (hl:0<l) (hq:0<q) (hv:v<l) (hd:3≤d)
    (hv0:0<v) (hJ:3≤J) (hJd:J≤d)
    (hBefore:(J-1)*(q*l+v)<k*l) (hCover:k*l≤J*(q*l+v))
    (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ)
    (hKill:∀ X₀:ℕ→Fin l→ℂ,
      (∀ i, i<J → ∀ u:Fin (q*l+v),
        dotProduct (ζ u) (fun x=>(intervalPoly1338 X₀ ((i*(q*l+v))/l)
          (intervalWidth1338 l (i*(q*l+v)) (min ((i+1)*(q*l+v)) (k*l))) x).eval (t u))=0) →
      ∀ r, r<k → ∀ x, X₀ r x=0) :
    ∃ (W:Fin d→ℕ) (col:∀j:Fin d,Fin (W j)→Fin k)
      , 2≤W ⟨0,by omega⟩ ∧ 2≤W ⟨1,by omega⟩ ∧
      (∑j,W j)≤k+d-1 ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s) x)=0) → X=0 := by
  classical
  let m:=q*l+v
  have hm:0<m:=by unfold m;omega
  let a (i:ℕ):=i*m
  let b (i:ℕ):=min ((i+1)*m) (k*l)
  let W0 (i:ℕ):=intervalWidth1338 l (a i) (b i)
  let W (j:Fin d):=if j.val<J then W0 j.val else 0
  have hsmall (i:ℕ) (hi:i<J) : a i<k*l := by
    have hh:=Nat.mul_le_mul_right m (show i≤J-1 by omega)
    exact hh.trans_lt hBefore
  have hnon (i:ℕ) (hi:i<J) : a i<b i := by
    unfold a b
    apply lt_min
    · rw [Nat.add_mul,one_mul];omega
    · exact hsmall i hi
  have hfull (i:ℕ) (hi:i+1<J) : b i=a i+q*l+v := by
    have hh: b i=a (i+1):=min_eq_left (Nat.le_of_lt (hsmall (i+1) hi))
    rw [hh];simp [a,m,Nat.add_mul,Nat.add_assoc]
  have hcolbound (j:Fin d) (s:Fin (W j)) : a j.val/l+s.val<k := by
    by_cases hj:j.val<J
    · have hs:=s.isLt
      change s.val < (if j.val<J then W0 j.val else 0) at hs
      rw [if_pos hj] at hs
      have hLast := interval_last_column1338 (l:=l) (hnon j.val hj)
      have hB : b j.val≤k*l := min_le_right _ _
      have hdiv : (b j.val-1)/l<k := (Nat.div_lt_iff_lt_mul hl).mpr (by have:=hnon j.val hj;omega)
      change a j.val/l+(W0 j.val-1)=(b j.val-1)/l at hLast
      omega
    · have hs:=s.isLt
      change s.val<(if j.val<J then W0 j.val else 0) at hs
      rw [if_neg hj] at hs
      omega
  let col : ∀j:Fin d,Fin (W j)→Fin k := fun j s=>⟨a j.val/l+s.val,hcolbound j s⟩
  have htwo (j:Fin d) (hj:j.val+1<J) : 2≤W j := by
    change 2≤(if j.val<J then W0 j.val else 0)
    rw [if_pos (by omega : j.val<J)]
    unfold W0
    rw [hfull j.val hj]
    rcases interval_full_split_arithmetic1338 (a:=a j.val) hl hq hv0 hv with ⟨_,hN,_⟩|⟨_,_,hN,_⟩|⟨_,_,hN,_⟩ <;> omega
  have hsum : (∑j:Fin d,W j)≤k+d-1 := by
    have hs:=interval_total_width1405 hl hm (by omega : 0<J) hBefore hCover
    change (∑ i:Fin J,W0 i.val)≤k+J-1 at hs
    unfold W
    rw [Fin.sum_univ_eq_sum_range (fun i=>if i<J then W0 i else 0)]
    have he : (∑ i ∈ Finset.range d,if i<J then W0 i else 0)=∑ i ∈ Finset.range J,W0 i := by
      calc
        _=∑ i ∈ Finset.range J,if i<J then W0 i else 0 := by
          symm;apply Finset.sum_subset (Finset.range_mono hJd)
          intro i _ hi
          rw [if_neg (fun h=>hi (Finset.mem_range.mpr h))]
        _=_ := by apply Finset.sum_congr rfl;intro i hi;rw [if_pos (Finset.mem_range.mp hi)]
    rw [he,←Fin.sum_univ_eq_sum_range W0]
    omega
  refine ⟨W,col,htwo ⟨0,by omega⟩ (by dsimp;omega),htwo ⟨1,by omega⟩ (by dsimp;omega),hsum,?_⟩
  intro X hChecks
  let X₀:ℕ→Fin l→ℂ:=fun r x=>if hr:r<k then X ⟨r,hr⟩ x else 0
  have hC (i:ℕ) (hi:i<J) (u:Fin (q*l+v)) :
      dotProduct (ζ u) (fun x=>(intervalPoly1338 X₀ (a i/l) (W0 i) x).eval (t u))=0 := by
    let j:Fin d:=⟨i,by omega⟩
    have hWj:W j=W0 i:=if_pos hi
    have he (x:Fin l) : (intervalPoly1338 X₀ (a i/l) (W0 i) x).eval (t u)=
        ∑ s:Fin (W j),t u^s.val*X (col j s) x := by
      rw [←hWj]
      unfold intervalPoly1338
      rw [Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl
      intro s _
      rw [eval_monomial,mul_comm]
      congr 1
      change X₀ (a j.val/l+s.val) x=X (col j s) x
      unfold X₀
      rw [dif_pos (hcolbound j s)]
    simpa only [he] using hChecks j u
  have hz:=hKill X₀ hC
  funext r x
  have hh:=hz r.val r.isLt x
  simpa [X₀,r.isLt] using hh

#print axioms contiguous_schedule_from_test1405
end
end RectangularH3.Four.V24
