import CoreFanMotionSeedCoeffs353
import CoreFanGalePivotDerivative540
import CoreFanMotionGaleMax351
import CoreFanMotionSeedRestore347

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module Polynomial RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 1400000 in
/-- On the original fixed-pair motion, read the normalized conormal derivative
by a fixed linear map of the admissible word velocity. -/
theorem literal_seed_realizes_pivot_derivative541 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H]
    (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hS : IsUnit ((literalThird343 s m).submatrix _root_.id Sum.inr).det) :
    let Z := literalThird343 s m
    let Γ := normalizedSeedGale341 Z
    let Kp := fun i => seedPairSpace343 m (s i)
    let D := fun i => Fin (finrank ℂ (Kp i))
    let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
      fun i j => (Module.finBasis ℂ (Kp i) j).val
    ∃ f : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
      pairValues B f = C * Z ∧
      ∀ g : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
        (∀ j, (fun p => (fixedPairGale B Γ * g) (j,p) ()) ∈ Support131 B f) →
        ∃ d e q : ℂ[X], ∃ R : Matrix (Fin c) (Fin r) ℂ[X],
          ∃ T : Matrix (Fin a × Fin b) (Fin c) ℂ[X],
          ∃ N : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ[X],
          d.eval 0=1 ∧ e.eval 0=1 ∧ q.eval 0≠0 ∧ physicalMarkCurve324 m R e 0=m ∧
          atParam T 0=C ∧ atParam N 0=f ∧ pCoeff 1 N=d.coeff 1 • f+g ∧
          pCoeff 1 T-d.coeff 1 • C =
            (pairValues B g).submatrix _root_.id Sum.inr * (Z.submatrix _root_.id Sum.inr)⁻¹ ∧
          ∀ t, q.eval t≠0 → d.eval t≠0 ∧ e.eval t≠0 ∧
            literalJac293 (physicalMarkCurve324 m R e t) *ᵥ
              (fun p => (d.eval t)⁻¹ * (T p.1 p.2).eval t)=0 ∧
            ((d.eval t)⁻¹ • atParam T t) * (Matrix.of (physicalMarkCurve324 m R e t).z).transpose =
              (pairValues B ((d.eval t)⁻¹ • atParam N t)).submatrix _root_.id s.symm := by
  classical
  dsimp only
  let Z := literalThird343 s m
  let Γ := normalizedSeedGale341 Z
  let Kp := fun i => seedPairSpace343 m (s i)
  let D := fun i => Fin (finrank ℂ (Kp i))
  let bas := fun i => Module.finBasis ℂ (Kp i)
  let B (i : H ⊕ Fin c) (j : D i) := (bas i j).val
  let S := Z.submatrix _root_.id Sum.inr
  obtain ⟨f,hf,_,_⟩ := literal_seed_gale_coeffs343 s m C h hS
  refine ⟨f,hf,fun g hg => ?_⟩
  obtain ⟨d,e,q,R,T,N,hd,he,hq,hf0,hN1,hC0,hZ0,hArc⟩ :=
    actual_gale_arc_restores_seed347 B Z C f g hS hf
      (literal_max_implies_gale_max351 s m hMax hS bas) hg
  let R' := R.submatrix _root_.id s.symm
  let m' (t : ℂ) := physicalMarkCurve324 m R' e t
  have hm0 : m' 0=m := by
    have h : (m' 0).z=m.z := by
      funext i k
      change (e.eval 0)⁻¹ * (R k (s.symm i)).eval 0=m.z i k
      rw [he,inv_one,one_mul]
      have hh := congrFun (congrFun hZ0 k) (s.symm i)
      simpa [atParam,Z,literalThird343] using hh
    unfold m' physicalMarkCurve324 at *
    cases m
    congr
  have hRead (t : ℂ) (ht : q.eval t≠0) :
      atParam T t * S = (pairValues B (atParam N t)).submatrix _root_.id Sum.inr := by
    obtain ⟨htd,_,_,hRead⟩ := hArc t ht
    have hsc : pairValues B ((d.eval t)⁻¹ • atParam N t) =
        (d.eval t)⁻¹ • pairValues B (atParam N t) := by
      have hz : pairValues B (0 : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ)=0 := by
        apply Matrix.ext
        intro i j
        simp [pairValues]
      simpa only [add_zero,hz] using gauge_word_add_scale293 B (atParam N t) 0 (d.eval t)⁻¹
    rw [Matrix.smul_mul,hsc] at hRead
    change (d.eval t)⁻¹ • (atParam T t * S) = (d.eval t)⁻¹ • (pairValues B (atParam N t)).submatrix _root_.id Sum.inr at hRead
    have hh := congrArg (fun M : Matrix (Fin a × Fin b) (Fin c) ℂ => d.eval t • M) hRead
    simpa only [smul_smul,mul_inv_cancel₀ htd,one_smul] using hh
  have hfS : (pairValues B f).submatrix _root_.id Sum.inr=atParam T 0*S := by
    rw [hf,hC0]
    exact (descended_seed_gale341 Z C hS).2
  have hQ : q≠0 := fun h => hq (by rw [h,eval_zero])
  have hFirst := gale_pivot_conormal_coefficient540 B S hS T N f g d q hQ hfS hN1 hRead
  rw [hC0] at hFirst
  refine ⟨d,e,q,R',T,N,hd,he,hq,hm0,hC0,hf0,hN1,hFirst,fun t ht => ?_⟩
  obtain ⟨hdt,het,hProd,hRead⟩ := hArc t ht
  refine ⟨hdt,het,?_⟩
  let Ct : Matrix (Fin a × Fin b) (Fin c) ℂ := (d.eval t)⁻¹ • atParam T t
  let ft := (d.eval t)⁻¹ • atParam N t
  have hDesc : Ct * (Matrix.of (m' t).z).transpose =
      (pairValues B ft).submatrix _root_.id s.symm := by
    ext p i
    have hh := congrFun (congrFun hProd p) (s.symm i)
    have hEval (k : Fin c) (j : H ⊕ Fin c) :
        (R.map (Polynomial.evalRingHom t)) k j=(R k j).eval t := rfl
    simpa only [m',physicalMarkCurve324,R',Ct,ft, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, atParam, id_eq,hEval]
      using hh
  have hmB (i : H ⊕ Fin c) (j : D i) :=
    (mem_seedPairSpace343 m (s i) (B i j)).mp (bas i j).property
  exact ⟨literal_kernel_restored_gale_word323 s (m' t) B ft Ct hDesc S hS hRead
    (fun i j v => (hmB i v).1 j) (fun i k v => (hmB i v).2.1 k)
    (fun i v l => (hmB i v).2.2 l),hDesc⟩

#print axioms literal_seed_realizes_pivot_derivative541
end
end RectangularH3.FortyEight.SmallWide
