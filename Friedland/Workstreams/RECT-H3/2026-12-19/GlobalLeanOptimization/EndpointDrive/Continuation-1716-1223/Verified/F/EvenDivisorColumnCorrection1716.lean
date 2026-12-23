import EvenDivisorPhysicalMixedValue1716
import EvenDivisorSourceVelocity1716
import EvenDivisorPriorEliminate1550
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
/-- One actual compensated source column gives the correction column
required by hC of epsilon_tangent_grid1550. This is a true image
statement, not just cancellation in an independently chosen quotient. -/
theorem physical_prior_correction_column1716 {a B c r m q k : ℕ}
    (J : Fin m ↪ Fin r) (T : Fin r → ℂ) (ht : Function.Injective (T ∘ J))
    (Y : Matrix (Fin B) (Fin m) ℂ)
    (E : Fin q → Fin a → ℂ) (e1 e2 : Fin a → ℂ)
    (x p₀ : Fin r → Fin a → ℂ) (y : Fin r → Fin B → ℂ) (z : Fin r → Fin c → ℂ)
    (hy : ∀ j b,y (J j) b=Y b j)
    (hx : ∀ j h,x (J j) h=e1 h+T (J j)*e2 h)
    (hp₀ : ∀ j h,p₀ (J j) h=∑ g,E g h*T (J j)^2)
    (G : Fin q → Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (i : Fin m) (w : PriorCols1550 m q → ℂ)
    (hw : (priorTest1550 (T ∘ J) Y G i).mulVec w=0)
    (hRead : ∀ Φ : (TensorIndex a B c → ℂ) →ₗ[ℂ] ℂ,
      (∀ v, Φ ((tangentMatrix x y z).mulVec v)=0) →
      ∃ X : Fin q → Fin k → ℂ,
        (∀ g h, dotProduct (X g) (fun r=>∑ b,G g r (h,b)*Y b i)=0) ∧
        (∀ g (v : Fin B → ℂ),
          Φ (fun (h,b,f)=>E g h*v b*z (J i) f) =
            dotProduct (X g) (fun r=>∑ b,G g r (0,b)*v b))) :
    let W := Function.extend J (w ∘ Sum.inl) (fun _=>0)
    let d := evenDivisorDependency1225 T W e2 y z (J i)
    ∃ u, (tangentMatrix x y z).mulVec u =
      (tangentMatrix (fun j h=>x j h+p₀ j h) y z - tangentMatrix x y z).mulVec d := by
  classical
  dsimp only
  let M := tangentMatrix x y z
  let N := tangentMatrix (fun j h=>x j h+p₀ j h) y z - M
  let v := w ∘ Sum.inl
  let W := Function.extend J v (fun _=>0)
  let d := evenDivisorDependency1225 T W e2 y z (J i)
  change N.mulVec d ∈ LinearMap.range M.mulVecLin
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro Φ hΦ
  have hAnn (u : ArmIndex a B c r → ℂ) : Φ (M.mulVec u)=0 :=
    (Submodule.mem_dualAnnihilator Φ).mp hΦ _ ⟨u,rfl⟩
  obtain ⟨X,hOrd,hX⟩ := hRead Φ hAnn
  obtain ⟨hY,hCancel⟩ := prior_joint_cancels1550 (T ∘ J) Y G i X w hw hOrd
  have hOld (j : Fin r) (hj : W j≠0) : ∃ l,J l=j := by
    by_contra hn
    exact hj (Function.extend_apply' _ _ _ hn)
  have hYW (b : Fin B) : ∑ j,W j*y j b=0 := by
    rw [paper_extend_sum1302 J v (fun j=>y j b)]
    simpa only [Matrix.mulVec,dotProduct,mul_comm,Pi.zero_apply,hy] using congrFun hY b
  have hO (g : Fin q) : Φ (fun (a,b,f)=>E g a*y (J i) b*z (J i) f)=0 := by
    simp_rw [hy]
    exact (hX g (fun b=>Y b i)).trans (hOrd g 0)
  let p := fun j h => ∑ g,E g h*T j^2
  have hp : (tangentMatrix (fun j h=>x j h+p₀ j h) y z).mulVec d =
      (tangentMatrix (fun j h=>x j h+p j h) y z).mulVec d := by
    simpa only [one_mul] using
      physical_dependency_source_velocity1716 J T v e2 x p₀ p y z i 1 hp₀
  have hv := physical_mixed_value1716 T W e1 e2 0 E x y z (J i) 0 0 1 (hx i)
    (fun j hj=>by obtain ⟨l,rfl⟩:=hOld j hj; exact hx l)
    (fun j hji hj he=>by obtain ⟨l,rfl⟩:=hOld j hj; exact hji (congrArg J (ht he)))
    hYW Φ hO (by simp only [Pi.zero_apply,zero_mul]; change Φ 0=0; exact map_zero Φ)
  have hMoment (b : Fin B) : (∑ j,T j*W j*y j b) =
      (Y.mulVec (fun j=>(T ∘ J) j * v j)) b := by
    calc
      _=∑ j,W j*(T j*y j b) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=_ := by
        rw [paper_extend_sum1302 J v (fun j=>T j*y j b)]
        simp only [Matrix.mulVec,dotProduct,Function.comp_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [hy]
        ring
  simp only [Pi.zero_apply,mul_zero,zero_mul,add_zero,one_mul] at hv
  simp_rw [hMoment,hX] at hv
  have hLead : (∑ g,dotProduct (X g) (fun r=>∑ b,G g r (0,b)*
      (Y.mulVec (fun j=>(T ∘ J) j * v j)) b))=0 :=
    Finset.sum_eq_zero (fun g _=>hCancel g)
  rw [hLead] at hv
  change Φ ((tangentMatrix (fun j h=>x j h+p j h) y z).mulVec d)=0 at hv
  change Φ ((tangentMatrix (fun j h=>x j h+p₀ j h) y z-M).mulVec d)=0
  rw [Matrix.sub_mulVec,map_sub,hp,hv,hAnn,sub_self]
end
end RectangularH3.EvenDivisor
