import CoreFanPhysicalTransport342
import CoreFanLiteralRankOpen294

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

variable {I D σ : Type*} [Fintype I]

/-- For algebraically free entries the chosen column family is independent
on a nonempty open. The coordinate restriction witnessing this is fixed. -/
theorem physical_matrix_family_open343 (e : I × D ↪ σ) (rows : I ↪ D) :
    Generic (fun z : σ → ℂ => LinearIndependent ℂ (fun i d => z (e (i,d)))) := by
  classical
  let M : Matrix I I (MvPolynomial σ ℂ) := Matrix.of fun j i => X (e (i,rows j))
  let z₀ : σ → ℂ := Function.extend e
    (fun p => if p.2 = rows p.1 then 1 else 0) 0
  have hId : M.map (eval z₀) = 1 := by
    ext j i
    simp only [M, Matrix.map_apply, Matrix.of_apply, eval_X]
    unfold z₀
    rw [Function.Injective.extend_apply e.injective]
    simp [Matrix.one_apply, rows.injective.eq_iff]
  apply (generic_injective M ⟨z₀, by
    rw [hId]
    intro v w h
    simpa only [Matrix.one_mulVec] using h⟩).mono
  intro z hz
  let restrict : (D → ℂ) →ₗ[ℂ] (I → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (rows i)
  apply LinearIndependent.of_comp restrict
  have hcol : restrict ∘ (fun i d => z (e (i,d))) = (M.map (eval z)).col := by
    funext i j
    change z (e (i,rows j)) = eval z (X (e (i,rows j)))
    rw [eval_X]
  rw [hcol]
  exact Matrix.mulVec_injective_iff.mp hz 

/-- Independence of both selected actual mark factors is imposed on the
same original arm parameters, also when they live inside a Gram chart. -/
theorem physical_literal_frame_open343 {a b c r k : ℕ}
    (e : Arm293 a b c r ↪ σ) (t : Fin k ↪ Fin r) (ha : k ≤ a) (hb : k ≤ b) :
    Generic (fun z : σ → ℂ =>
      LinearIndependent ℂ (fun i => (literalMarkOf294 (z ∘ e)).x (t i)) ∧
      LinearIndependent ℂ (fun i => (literalMarkOf294 (z ∘ e)).y (t i))) := by
  let A : Fin k × Fin a ↪ σ :=
    ⟨fun p => e (t p.1,.inl p.2), by
      intro p q h
      have hh := Prod.mk.inj (e.injective h)
      exact Prod.ext (t.injective hh.1) (Sum.inl.inj hh.2)⟩
  let B : Fin k × Fin b ↪ σ :=
    ⟨fun p => e (t p.1,.inr (.inl p.2)), by
      intro p q h
      have hh := Prod.mk.inj (e.injective h)
      exact Prod.ext (t.injective hh.1) (Sum.inl.inj (Sum.inr.inj hh.2))⟩
  exact (physical_matrix_family_open343 A (Fin.castLEEmb ha)).and
    (physical_matrix_family_open343 B (Fin.castLEEmb hb))

#print axioms physical_literal_frame_open343
end
end RectangularH3.FortyEight.SmallWide
