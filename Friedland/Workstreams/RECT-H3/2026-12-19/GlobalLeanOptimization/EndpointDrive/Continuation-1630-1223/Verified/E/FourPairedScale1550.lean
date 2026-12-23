import FourPairedRootTests1550
import Mathlib.Algebra.Polynomial.Roots
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- V24 §6.19 q=1: take repeated W roots on a common nonzero scalar
line. On the actual final δ coordinates the adjugate rows have identity
restriction at parameter zero, so the exact determinant and every B
evaluation determinant can be required nonzero at a finite common
nonzero parameter. Distinctness of original root values is preserved by
the same scaling. -/
theorem paired_scaled_tail1550 {l δ n:ℕ}
    (B:Matrix (Fin l) (Fin l) ℂ[X])
    (h0:B.map (evalRingHom 0)=1)
    (t:Fin n→ℂ) (D:Fin δ→Fin n) (K:Fin δ↪Fin l) :
    ∃σ:ℂ,σ≠0 ∧ (∀i,(B.map (evalRingHom (t i*σ))).det≠0) ∧
      (Matrix.of (fun a b=>((B.map (evalRingHom (t (D a)*σ))).adjugate) (K a) (K b))).det≠0 := by
  classical
  let Cᵢ (i:Fin n):Matrix (Fin l) (Fin l) ℂ[X]:=B.map (compRingHom (C (t i)*X))
  have hc (i:Fin n) (σ:ℂ):(Cᵢ i).map (evalRingHom σ)=B.map (evalRingHom (t i*σ)) := by
    ext a b
    simp [Cᵢ,eval_comp]
  let T:Matrix (Fin δ) (Fin δ) ℂ[X]:=Matrix.of (fun a b=>(Cᵢ (D a)).adjugate (K a) (K b))
  have hT (σ:ℂ):T.map (evalRingHom σ)=Matrix.of
      (fun a b=>((B.map (evalRingHom (t (D a)*σ))).adjugate) (K a) (K b)) := by
    ext a b
    have hh:=RingHom.map_adjugate (evalRingHom σ) (Cᵢ (D a))
    change ((Cᵢ (D a)).adjugate.map (evalRingHom σ)) = ((Cᵢ (D a)).map (evalRingHom σ)).adjugate at hh
    rw [hc] at hh
    exact congrFun (congrFun hh (K a)) (K b)
  have hC0(i:Fin n):(Cᵢ i).det.eval 0=1 := by
    rw [show (Cᵢ i).det.eval 0=(evalRingHom 0) (Cᵢ i).det from rfl,
      RingHom.map_det]
    change ((Cᵢ i).map (evalRingHom 0)).det=1
    rw [hc,mul_zero,h0,Matrix.det_one]
  have hT0:T.det.eval 0=1 := by
    rw [show T.det.eval 0=(evalRingHom 0) T.det from rfl,RingHom.map_det]
    change (T.map (evalRingHom 0)).det=1
    rw [hT]
    have he : Matrix.of (fun a b=>((B.map (evalRingHom (t (D a)*0))).adjugate) (K a) (K b)) =
        (1:Matrix (Fin δ) (Fin δ) ℂ) := by
      ext a b
      simp only [Matrix.of_apply,mul_zero,h0,Matrix.adjugate_one,Matrix.one_apply,K.injective.eq_iff]
    rw [he,Matrix.det_one]
  let P:ℂ[X]:=X*(∏i:Fin n,(Cᵢ i).det)*T.det
  have hP:P≠0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ hz=>?_))) ?_
    · have hh:=hC0 i
      rw [hz,eval_zero] at hh
      exact zero_ne_one hh
    · intro hz
      rw [hz,eval_zero] at hT0
      exact zero_ne_one hT0
  obtain ⟨σ,hσ⟩:∃σ:ℂ,P.eval σ≠0 := by
    by_contra! hh
    apply hP
    apply eq_zero_of_infinite_isRoot
    have he:{a:ℂ|P.IsRoot a}=Set.univ:=by
      ext a
      simp [IsRoot,hh a]
    rw [he]
    exact Set.infinite_univ
  have hp : σ*(∏i:Fin n,(Cᵢ i).det.eval σ)*T.det.eval σ≠0 := by
    simpa [P,eval_prod] using hσ
  have hσ0:σ≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).1
  have hprod:(∏i:Fin n,(Cᵢ i).det.eval σ)≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).2
  have hTd:T.det.eval σ≠0:=(mul_ne_zero_iff.mp hp).2
  refine ⟨σ,hσ0,?_,?_⟩
  · intro i
    have hh: (Cᵢ i).det.eval σ≠0 := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    change (evalRingHom σ) (Cᵢ i).det≠0 at hh
    rw [RingHom.map_det] at hh
    change ((Cᵢ i).map (evalRingHom σ)).det≠0 at hh
    rwa [hc] at hh
  · change (evalRingHom σ) T.det≠0 at hTd
    rw [RingHom.map_det] at hTd
    change (T.map (evalRingHom σ)).det≠0 at hTd
    rwa [hT] at hTd

#print axioms paired_scaled_tail1550
end
end RectangularH3.Four.V24
