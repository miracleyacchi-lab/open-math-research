import EvenDivisorUnderfillWidths1520
import EvenDivisorPrefixRank1405
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Actual independent rows of all d₀ complete, nonaligned intervals
in the underfilled case. The solution coordinates are one original
Fin k × Fin l array. The accepted prefixTest full-row-rank witness
is transported without duplicating a shared cut column. -/
theorem underfill_actual_schedule1520 {l q v k J:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:2≤J)
    (hLen:J*(q*l+v)<k*l) :
    ∃ (W:Fin J→ℕ) (col:∀j:Fin J,Fin (W j)→Fin k)
      (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      (∑j,W j)≤k+J-1 ∧
      (∀j,2≤W j) ∧
      Function.Injective t ∧ (∀ i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ y:Fin J×Fin (q*l+v)→ℂ,
        ∃ X:Fin k×Fin l→ℂ,∀ j i,
          dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s,x))=y (j,i) := by
  classical
  let m:=q*l+v
  let W (j:Fin J):=intervalWidth1338 l (j.val*m) ((j.val+1)*m)
  obtain ⟨hcol,hpos,hsum⟩:=underfill_width_budget1520 hl hq hvl hJ hLen
  change (∀j:Fin J,∀ s:Fin (W j),j.val*m/l+s.val<k) at hcol
  let col : ∀j:Fin J,Fin (W j)→Fin k:=fun j s=>⟨j.val*m/l+s.val,hcol j s⟩
  have htwo (j:Fin J):2≤W j:=by
    unfold W m
    have he:(j.val+1)*(q*l+v)=j.val*(q*l+v)+q*l+v:=by ring
    rw [he]
    rcases interval_full_split_arithmetic1338 (a:=j.val*(q*l+v)) hl hq hv hvl with
      ⟨_,hN,_⟩|⟨_,_,hN,_⟩|⟨_,_,hN,_⟩ <;> omega
  have hsum':(∑j,W j)≤k+J-1 := by
    rcases hsum with h|⟨h,_⟩
    · exact h.trans (by omega)
    · exact h
  obtain ⟨t,ζ,ht,ht0,hζ,hS⟩:=partial_receiver_surj1405 hl hq hv hvl (by omega : 0<J) hLen.le
  refine ⟨W,col,t,ζ,hsum',htwo,ht,ht0,hζ,?_⟩
  intro y
  obtain ⟨X,hX⟩:=hS y
  refine ⟨fun r=>X (finProdFinEquiv r),?_⟩
  intro j i
  have hh:=congrFun hX (j,i)
  rw [prefix_test_readback1405] at hh
  change dotProduct (ζ i) (fun x=>(intervalPoly1338 (flatColumns1405 k l X) (j.val*m/l) (W j) x).eval (t i))=y (j,i) at hh
  have he (x:Fin l) :
      (intervalPoly1338 (flatColumns1405 k l X) (j.val*m/l) (W j) x).eval (t i)=
        ∑s:Fin (W j),t i^s.val*X (finProdFinEquiv (col j s,x)) := by
    unfold intervalPoly1338
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Polynomial.eval_monomial,mul_comm]
    congr 1
    have heq:(finProdFinEquiv (col j s,x)).val=(j.val*m/l+s.val)*l+x.val:=by
      change x.val+l*(j.val*m/l+s.val)=(j.val*m/l+s.val)*l+x.val
      ac_rfl
    have hlt:(j.val*m/l+s.val)*l+x.val<k*l:=heq ▸ (finProdFinEquiv (col j s,x)).isLt
    rw [flatColumns1405,dif_pos hlt]
    exact congrArg X (Fin.ext heq.symm)
  simpa only [he] using hh

#print axioms underfill_actual_schedule1520
end
end RectangularH3.Four.V24
