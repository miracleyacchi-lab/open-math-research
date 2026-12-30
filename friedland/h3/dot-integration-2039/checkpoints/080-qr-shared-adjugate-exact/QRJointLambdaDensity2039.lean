import FBRationalCurveDensityV4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Source-only. Generic joint lambda density from ACTUAL normalized
   Plucker curve supply with a surjective projected derivative. The
   actual D-rank movement of H3 must supply 'moves'; not inferred here.
   No independent raw rank witness used. -/
namespace FAHall2039
open scoped BigOperators
open MvPolynomial Polynomial
set_option Elab.async false
set_option maxHeartbeats 5000000

variable {K H Q : Type*} [Field K] [Infinite K] [Fintype Q] [DecidableEq Q]

private theorem sumSplit2039 (f : Q→K) (q0:Q) :
    (∑q:Q,f q)=f q0+∑q∈(Finset.univ.erase q0),f q := by
  have h:=Finset.sum_erase_add _ (fun q=>f q) (Finset.mem_univ q0)
  rw [←h,add_comm]

/-- If the actual normalized-Plucker family admits every projected
    tangent value at z0 for the dual forms lambda0, all lambda arrays
    annihilating SOME actual family member are polynomially dense. -/
theorem jointLambdaDensity2039
    (S : Set (Q→K)) (q0:Q) (z0:Q→K) (lam0:H→Q→K)
    (hz:z0 q0=1) (ha:∀h,∑q,lam0 h q*z0 q=0)
    (moves:∀ v:H→K,∃(den:Polynomial K)(num:Q→Polynomial K),
      den.eval 0≠0 ∧ num q0=0 ∧
      (∀h,∑q,lam0 h q*(num q).eval 0=den.eval 0*v h) ∧
      (∀t:K,den.eval t≠0→(fun q=>z0 q+t*(num q).eval t/den.eval t)∈S))
    (test:MvPolynomial (H×Q) K) (ne:test≠0) :
    ∃lam:(H×Q)→K, ∃ z∈S,
      (∀h,∑q,lam (h,q)*z q=0) ∧ MvPolynomial.eval lam test≠0 := by
  classical
  let target : Set ((H×Q)→K) := {l | ∃ z∈S,∀h,∑q,l (h,q)*z q=0}
  let O:=Finset.univ.erase q0
  have curves : ∀ β:(H×Q)→K, ∃(den:Polynomial K)(n:(H×Q)→Polynomial K),
      den.eval 0≠0 ∧ (∀i,(n i).eval 0=den.eval 0*β i) ∧
      (∀t:K,den.eval t≠0→(fun i=>lam0 i.1 i.2+t*(n i).eval t/den.eval t)∈target) := by
    intro β
    let v (h:H):K := -(∑q,β (h,q)*z0 q)
    obtain ⟨den,num,hd,np,mov,actual⟩:=moves v
    let terms (h:H) (q:Q) : Polynomial K :=
      (Polynomial.C (β (h,q)*z0 q))*den+
        Polynomial.C (lam0 h q)*num q+
        Polynomial.X*Polynomial.C (β (h,q))*num q
    let n (i:H×Q):Polynomial K :=
      if i.2=q0 then -(∑q∈O,terms i.1 q) else Polynomial.C (β i)*den
    have termEval (h:H) (q:Q) (t:K) :
        (terms h q).eval t = β (h,q)*z0 q*den.eval t+
          lam0 h q*(num q).eval t+t*β (h,q)*(num q).eval t := by
      simp [terms,Polynomial.eval_add,Polynomial.eval_mul]
    refine ⟨den,n,hd,?_,?_⟩
    · rintro ⟨h,q⟩
      by_cases he:q=q0
      · subst q
        have hm:=mov h
        rw [sumSplit2039 (fun q=>lam0 h q*(num q).eval 0) q0,np,
          Polynomial.eval_zero,mul_zero,zero_add] at hm
        have hb:=sumSplit2039 (fun q=>β (h,q)*z0 q) q0
        rw [hz,mul_one] at hb
        change (n (h,q0)).eval 0=den.eval 0*β (h,q0)
        simp only [n,Prod.snd,Prod.fst,if_pos rfl,Polynomial.eval_neg,Polynomial.eval_finsetSum]
        have heq : (∑q∈O,(terms h q).eval 0)=
            (∑q∈O,β (h,q)*z0 q)*den.eval 0+
              ∑q∈O,lam0 h q*(num q).eval 0 := by
          simp only [termEval,zero_mul,add_zero,Finset.sum_add_distrib,Finset.sum_mul]
        rw [heq,hm]
        unfold v
        rw [hb]
        ring
      · simp [n,he,Polynomial.eval_mul,mul_comm]
    · intro t ht
      let z (q:Q):K:=z0 q+t*(num q).eval t/den.eval t
      let l (i:H×Q):K:=lam0 i.1 i.2+t*(n i).eval t/den.eval t
      change ∃z'∈S,∀h,∑q,l (h,q)*z' q=0
      refine ⟨z,actual t ht,?_⟩
      intro h
      have zp:z q0=1 := by simp [z,np,hz]
      have off (q:Q) (hq:q∈O) : l (h,q)=lam0 h q+t*β (h,q) := by
        have hn:q≠q0:=Finset.ne_of_mem_erase hq
        simp only [l,n,Prod.snd,Prod.fst,if_neg hn,Polynomial.eval_mul,Polynomial.eval_C]
        field_simp
      have pn : den.eval t*(l (h,q0)-lam0 h q0) = -t*∑q∈O,(terms h q).eval t := by
        simp only [l,n,Prod.snd,Prod.fst,if_pos rfl,Polynomial.eval_neg,Polynomial.eval_finsetSum]
        field_simp
        <;> ring
      have one (q:Q) (hq:q∈O) :
          den.eval t*(l (h,q)*z q-lam0 h q*z0 q)=t*(terms h q).eval t := by
        rw [off q hq,termEval]
        dsimp [z]
        field_simp
        <;> ring
      have all : den.eval t*((∑q∈O,l (h,q)*z q)-
          ∑q∈O,lam0 h q*z0 q)=t*∑q∈O,(terms h q).eval t := by
        rw [←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        exact one
      have base:=ha h
      rw [sumSplit2039 (fun q=>lam0 h q*z0 q) q0,hz,mul_one] at base
      rw [sumSplit2039 (fun q=>l (h,q)*z q) q0,zp,mul_one]
      apply (mul_left_cancel₀ ht)
      rw [mul_zero]
      calc
        _ = den.eval t*(l (h,q0)-lam0 h q0)+
            den.eval t*((∑q∈O,l (h,q)*z q)-∑q∈O,lam0 h q*z0 q)+
            den.eval t*(lam0 h q0+∑q∈O,lam0 h q*z0 q) := by ring
        _ = 0 := by rw [pn,all,base,mul_zero];ring
  obtain ⟨lam,hm,hq⟩:=RectangularH3.FBOriginalV24.rational_curves_dense target
    (fun i=>lam0 i.1 i.2) curves test ne
  obtain ⟨z,zS,ann⟩:=hm
  exact ⟨lam,z,zS,ann,hq⟩

#print axioms jointLambdaDensity2039
end FAHall2039
