import EvenDivisorColumnCorrection1716
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
/-- Actual repeated source columns, with a separate original source
embedding for each column, supply hW and hC of epsilon_tangent_grid1550.
The columns are never relabelled in the global tangent matrix. -/
theorem physical_prior_WC1716 {a B c r m q k n : ℕ}
    (J : Fin n → Fin m ↪ Fin r) (T : Fin r → ℂ)
    (ht : ∀ g,Function.Injective (T ∘ J g))
    (Y : Fin n → Matrix (Fin B) (Fin m) ℂ)
    (E : Fin n → Fin q → Fin a → ℂ) (e1 e2 : Fin n → Fin a → ℂ)
    (x p₀ : Fin r → Fin a → ℂ) (y : Fin r → Fin B → ℂ) (z : Fin r → Fin c → ℂ)
    (hy : ∀ g j b,y (J g j) b=Y g b j)
    (hx : ∀ g j h,x (J g j) h=e1 g h+T (J g j)*e2 g h)
    (hp₀ : ∀ g j h,p₀ (J g j) h=∑ o,E g o h*T (J g j)^2)
    (G : Fin n → Fin q → Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (i : Fin n → Fin m) (w : Fin n → PriorCols1550 m q → ℂ)
    (hw : ∀ g,(priorTest1550 (T ∘ J g) (Y g) (G g) (i g)).mulVec (w g)=0)
    (hRead : ∀ g (Φ : (TensorIndex a B c → ℂ) →ₗ[ℂ] ℂ),
      (∀ v, Φ ((tangentMatrix x y z).mulVec v)=0) →
      ∃ X : Fin q → Fin k → ℂ,
        (∀ o h, dotProduct (X o) (fun r=>∑ b,G g o r (h,b)*Y g b (i g))=0) ∧
        (∀ o (v : Fin B → ℂ),
          Φ (fun (h,b,f)=>E g o h*v b*z (J g (i g)) f) =
            dotProduct (X o) (fun r=>∑ b,G g o r (0,b)*v b))) :
    let W : Matrix (ArmIndex a B c r) (Fin n) ℂ := fun a g =>
      evenDivisorDependency1225 T (Function.extend (J g) (w g ∘ Sum.inl) (fun _=>0))
        (e2 g) y z (J g (i g)) a
    (tangentMatrix x y z)*W=0 ∧
    ∃ C : Matrix (ArmIndex a B c r) (Fin n) ℂ,
      (tangentMatrix (fun j h=>x j h+p₀ j h) y z-tangentMatrix x y z)*W=tangentMatrix x y z*C := by
  classical
  dsimp only
  let d (g : Fin n) :=
      evenDivisorDependency1225 T (Function.extend (J g) (w g ∘ Sum.inl) (fun _=>0))
        (e2 g) y z (J g (i g))
  choose sol hSol using fun g =>
    physical_prior_correction_column1716 (J g) T (ht g) (Y g) (E g) (e1 g) (e2 g) x p₀ y z
      (hy g) (hx g) (hp₀ g) (G g) (i g) (w g) (hw g) (hRead g)
  refine ⟨?_,⟨fun a g=>sol g a,?_⟩⟩
  · ext ⟨u,b,f⟩ g
    change ((tangentMatrix x y z).mulVec (d g)) (u,b,f)=0
    let v := w g ∘ Sum.inl
    let ww := Function.extend (J g) v (fun _=>0)
    have hOld (j : Fin r) (hj : ww j≠0) : ∃ l,J g l=j := by
      by_contra hn
      exact hj (Function.extend_apply' _ _ _ hn)
    have hY := (prior_joint_cancels1550 (T ∘ J g) (Y g) (G g) (i g)
      (fun _ _=>0) (w g) (hw g) (by simp)).1
    have hYW (b : Fin B) : ∑ j,ww j*y j b=0 := by
      rw [paper_extend_sum1302 (J g) v (fun j=>y j b)]
      simpa only [Matrix.mulVec,dotProduct,mul_comm,Pi.zero_apply,hy] using congrFun hY b
    have hh := even_divisor_literal_first_coefficient1225 T ww (e1 g) (e2 g) x
      (fun _ _=>0) y z (J g (i g)) (hx g (i g))
      (fun j hj=>by obtain ⟨l,rfl⟩:=hOld j hj; exact hx g l)
      (fun j hji hj he=>by obtain ⟨l,rfl⟩:=hOld j hj; exact hji (congrArg (J g) (ht g he)))
      hYW 0 u b f
    simpa only [zero_mul,add_zero] using hh
  · ext p g
    exact (congrFun (hSol g) p).symm
end
end RectangularH3.EvenDivisor
