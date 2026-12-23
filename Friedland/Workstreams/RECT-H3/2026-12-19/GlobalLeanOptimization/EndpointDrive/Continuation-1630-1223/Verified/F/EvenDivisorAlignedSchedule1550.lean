import FourWholeCheckSchedule1405
import FourDesiredCheck1405
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- §6.159 aligned v=0 underfill. The d₀ complete width-q intervals
give square independent rows on their own real columns, embedded in
the original larger k-column array; no nonaligned carry is invoked. -/
theorem aligned_actual_schedule1550 {l q k J:ℕ}
    (hl:0<l) (hq:0<q) (hJ:2≤J) (hLen:J*q<k) :
    ∃ (W:Fin J→ℕ) (col:∀j:Fin J,Fin (W j)→Fin k)
      (t:Fin (q*l+0)→ℂ) (ζ:Fin (q*l+0)→Fin l→ℂ),
      (∑j,W j)=J*q ∧ (∀j,0<W j) ∧
      Function.Injective t ∧ (∀ i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ y:Fin J×Fin (q*l+0)→ℂ, ∃ X:Fin k×Fin l→ℂ,∀ j i,
        dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s,x))=y (j,i) := by
  classical
  let n:=J*q
  have hJn:J≤n:=by
    dsimp [n]
    calc
      J=J*1:=by simp
      _≤J*q:=Nat.mul_le_mul_left _ hq
  obtain ⟨W,col,t,ζ,hW,hSum,ht,ht0,hζ,hKill⟩:=
    whole_check_schedule1405 (l:=l) (v:=0) (k:=n) (d:=J) hq (by omega) (by omega)
      hJn (by dsimp [n]; rw [Nat.mul_comm])
  let T:Matrix (Fin J×Fin (q*l+0)) (Fin n×Fin l) ℂ:=
    fun r x=> (∑ s:Fin (W r.1),t r.2^s.val*testColumn1405 (col r.1) s x.1)*ζ r.2 x.2
  have hI:Function.Injective T.mulVec:=by
    intro X₁ X₂ hx
    let Z:=X₁-X₂
    have hZ:T.mulVec Z=0:=by rw [Matrix.mulVec_sub,hx,sub_self]
    let X:Fin n→Fin l→ℂ:=fun r x=>Z (r,x)
    have hEq (j:Fin J)(i:Fin (q*l+0)):
        dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s) x)=0:=by
      have hh:=congrFun hZ (j,i)
      change (∑ r:Fin n×Fin l,
        (∑s:Fin (W j),t i^s.val*testColumn1405 (col j) s r.1)*ζ i r.2*Z r)=0 at hh
      rw [testColumn_contraction1405] at hh
      exact hh
    have hh:=hKill X hEq
    apply sub_eq_zero.mp
    funext ⟨r,x⟩
    exact congrFun (congrFun hh r) x
  have hS:Function.Surjective T.mulVec:=by
    change Function.Surjective T.mulVecLin
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hI
    simp [Fintype.card_prod,n,Nat.mul_assoc]
  let emb:Fin n↪Fin k:=Fin.castLEEmb (by exact hLen.le)
  refine ⟨W,(fun j s=>emb (col j s)),t,ζ,hSum,(fun j=>(hW j).1),ht,ht0,hζ,?_⟩
  intro y
  obtain ⟨Z,hZ⟩:=hS y
  let X:Fin k×Fin l→ℂ:=Function.extend (emb.prodMap (Function.Embedding.refl (Fin l))) Z (fun _=>0)
  have hx (r:Fin n)(a:Fin l):X (emb r,a)=Z (r,a):= by
    change X ((emb.prodMap (Function.Embedding.refl (Fin l))) (r,a))=Z (r,a)
    exact (emb.prodMap (Function.Embedding.refl (Fin l))).injective.extend_apply _ _ _
  refine ⟨X,?_⟩
  intro j i
  have hh:=congrFun hZ (j,i)
  change (∑ r:Fin n×Fin l,
        (∑s:Fin (W j),t i^s.val*testColumn1405 (col j) s r.1)*ζ i r.2*Z r)=y (j,i) at hh
  rw [testColumn_contraction1405] at hh
  simpa only [hx] using hh
#print axioms aligned_actual_schedule1550
end
end RectangularH3.Four.V24
