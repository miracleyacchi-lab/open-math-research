import CoreFanGoodGramBasic510

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
noncomputable section

theorem generic_radial_independent511 {a b c r : ℕ} {V : Type*}
    (inc : Arm293 a b c r ↪ V) (hr : r≤a*b) :
    Generic (fun x : V → ℂ => LinearIndependent ℂ (literalRadial302 (x ∘ inc))) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin r ↪ Fin a × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  let P : Matrix (Fin r) (Fin r) (MvPolynomial V ℂ) :=
    Matrix.of fun i j => X (inc (j,.inl (e i).1)) * X (inc (j,.inr (.inl (e i).2)))
  let u : Arm293 a b c r → ℂ := fun p => match p.2 with
    | .inl j => if j=(e p.1).1 then 1 else 0
    | .inr (.inl j) => if j=(e p.1).2 then 1 else 0
    | .inr (.inr _) => 0
  let x₀ := Function.extend inc u (fun _ => 0)
  have hx₀ (p) : x₀ (inc p)=u p := inc.injective.extend_apply _ _ _
  have hP : P.map (eval x₀)=(1 : Matrix (Fin r) (Fin r) ℂ) := by
    ext i j
    simp only [P,Matrix.map_apply,Matrix.of_apply,map_mul,eval_X,hx₀,u,Matrix.one_apply]
    by_cases h : i=j
    · simp [h]
    · by_cases h₁ : (e i).1=(e j).1 <;> by_cases h₂ : (e i).2=(e j).2
      all_goals try simp [h,h₁,h₂]
      exact (h (e.injective (Prod.ext h₁ h₂))).elim
  have ev (x : V → ℂ) : eval x P.det = (P.map (eval x)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  refine ⟨P.det,?_,?_⟩
  · intro hn
    have h := ev x₀
    rw [hn,map_zero,hP,det_one] at h
    exact zero_ne_one h
  · intro x hx
    let p : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
      LinearMap.pi fun i => LinearMap.proj (e i)
    apply LinearIndependent.of_comp p
    have h := Matrix.linearIndependent_cols_of_det_ne_zero (show (P.map (eval x)).det ≠ 0 from (ev x) ▸ hx)
    have he : (P.map (eval x)).col = p ∘ literalRadial302 (x ∘ inc) := by
      funext i j
      simp [Matrix.col,P,literalRadial302,literalMarkOf294,p]
    exact he ▸ h

#print axioms generic_radial_independent511
end
end RectangularH3.FortyEight.SmallWide
