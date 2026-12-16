import UniformRelationRank28

/-! The coefficients retained by a projection may be only a subset of
    all unknowns. Additional coefficients are eliminated by existential
    projection, without a chart on the moving kernel. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {σ I J : Type*} [Fintype I] [Fintype J] {N ρ : ℕ}

theorem max_rank28 (M : Matrix I J (MvPolynomial σ ℂ)) :
    Contact.Generic (fun x : σ → ℂ =>
      ∀ y : σ → ℂ, Gale.rankC (M.map (eval y)) ≤ Gale.rankC (M.map (eval x))) := by
  let r := fun x : σ → ℂ => Gale.rankC (M.map (eval x))
  have hb : BddAbove (Set.range r) := by
    refine ⟨Fintype.card J,?_⟩
    rintro _ ⟨x,rfl⟩
    simpa only [finrank_pi] using LinearMap.finrank_range_le (M.map (eval x)).mulVecLin
  obtain ⟨z,hz⟩ := Nat.sSup_mem (Set.range_nonempty r) hb
  apply (Gale.generic_rank_ge M z).mono
  intro x hx y
  exact (le_csSup hb (Set.mem_range_self y)).trans (hz ▸ hx)

def retain28 (e : Fin N ↪ J) : (J → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
  LinearMap.pi fun j => LinearMap.proj (e j)

omit [Fintype I] in
theorem reindex_retain28 (M : Matrix I J (MvPolynomial σ ℂ)) (x : σ → ℂ)
    (e : Fin N ↪ J) (f : J ≃ Fin (Fintype.card J)) :
    (LinearMap.ker (M.map (eval x)).mulVecLin).map (retain28 e) =
    (LinearMap.ker ((M.submatrix id f.symm).map (eval x)).mulVecLin).map
      (restrict28 (e.trans f.toEmbedding)) := by
  classical
  have eq (v : J → ℂ) :
      ((M.submatrix id f.symm).map (eval x)).mulVecLin (v ∘ f.symm) =
        (M.map (eval x)).mulVecLin v := by
    funext i
    exact Equiv.sum_comp f.symm (fun j => eval x (M i j) * v j)
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w ∘ f.symm,LinearMap.mem_ker.mpr ((eq w).trans (LinearMap.mem_ker.mp hw)),?_⟩
    funext j
    change w (f.symm (f (e j))) = w (e j)
    rw [f.symm_apply_apply]
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w ∘ f,LinearMap.mem_ker.mpr ?_,rfl⟩
    rw [← eq,Function.comp_assoc,f.self_comp_symm,Function.comp_id]
    exact LinearMap.mem_ker.mp hw

theorem generic_projection_constant28 (M : Matrix I J (MvPolynomial σ ℂ))
    (e : Fin N ↪ J) (ρ : ℕ) :
    ∃ P : (σ → ℂ) → Prop, Contact.Generic P ∧
      ∀ x y, P x → P y → ∀ t : Fin ρ ↪ Fin N,
      finrank ℂ (((LinearMap.ker (M.map (eval x)).mulVecLin).map (retain28 e)).map
        (restrict28 t)) =
      finrank ℂ (((LinearMap.ker (M.map (eval y)).mulVecLin).map (retain28 e)).map
        (restrict28 t)) := by
  classical
  let f := Fintype.equivFin J
  let A := M.submatrix id f.symm
  let d := e.trans f.toEmbedding
  have h := (max_rank28 A).and
    (Contact.generic_forall (fun t : Fin ρ ↪ Fin N => max_rank28 (stack28 A (t.trans d))))
  refine ⟨_,h,?_⟩
  intro x y hx hy t
  rw [reindex_retain28 M x e f,reindex_retain28 M y e f,← Submodule.map_comp,← Submodule.map_comp]
  have hm : (restrict28 (K := ℂ) t).comp (restrict28 d) = restrict28 (t.trans d) := rfl
  rw [hm]
  have hx' := stack_count28 A (t.trans d) x
  have hy' := stack_count28 A (t.trans d) y
  rw [le_antisymm (hy.1 x) (hx.1 y),le_antisymm (hy.2 t x) (hx.2 t y)] at hx'
  exact Nat.add_right_cancel (hx'.trans hy'.symm)

#print axioms max_rank28
#print axioms reindex_retain28
#print axioms generic_projection_constant28
end
end RectangularH3.FortyEight
