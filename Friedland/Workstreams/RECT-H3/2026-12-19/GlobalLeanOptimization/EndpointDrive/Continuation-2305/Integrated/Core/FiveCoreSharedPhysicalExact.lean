import FiveCorePhysicalPivotExact
import FiveCorePhysicalBlockRestriction

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

def physicalRadials
    (x : ∀ g, Fin (r g) → Fin a → ℂ)
    (y : ∀ g, Fin (r g) → Fin (n g) → ℂ) :
    Matrix (Fin a × (Σ g, Fin (n g))) (Σ g, Fin (r g)) ℂ :=
  fun (i,j) v => x v.1 v.2 i * groupVector v.1 (y v.1 v.2) j

theorem physical_radials_apply
    (x : ∀ g, Fin (r g) → Fin a → ℂ)
    (y : ∀ g, Fin (r g) → Fin (n g) → ℂ)
    (c : (Σ g, Fin (r g)) → ℂ) (s : G) (i : Fin a) (j : Fin (n s)) :
    (physicalRadials x y *ᵥ c) (i,⟨s,j⟩) =
      ((rawBlockRadials (x s) (y s))ᵀ *ᵥ (fun v => c ⟨s,v⟩)) (i,j) :=
  sum_source_support s j (fun t v => x t v i) y c

theorem physical_quotient_apply
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (v : Fin a × (Σ g, Fin (n g)) → ℂ) (s : G) (k : Fin (h s)) :
    (physicalBlockQuotient F *ᵥ v) ⟨s,k⟩ =
      (F s *ᵥ (fun (i,j) => v (i,⟨s,j⟩))) k := by
  classical
  change (∑ j : Fin a × (Σ g,Fin (n g)), physicalBlockQuotient F ⟨s,k⟩ j * v j) =
    ∑ j : Fin a × Fin (n s), F s k j * v (j.1,⟨s,j.2⟩)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.univ_sigma_univ,Finset.sum_sigma,Finset.sum_eq_single s]
  · simp only [physicalBlockQuotient_same]
  · intro t _ ht
    exact Finset.sum_eq_zero (fun j _ => by rw [physicalBlockQuotient_other F ht,zero_mul])
  · simp

/-- The actual globally assembled quotient has exactly the radial kernel
at the same physical x,y as all the common pair and row certificates. -/
theorem physical_shared_chart_exact
    (x : ∀ g, Fin (r g) → Fin a → ℂ)
    (y : ∀ g, Fin (r g) → Fin (n g) → ℂ)
    (e : ∀ g, Fin (r g) ⊕ Fin (h g) ≃ Fin a × Fin (n g))
    (hd : ∀ g, (physicalPivotBlock (x g) (y g) (e g)).det ≠ 0) :
    let F := fun g => physicalBlockChart (x g) (y g) (e g)
    Function.Injective (physicalRadials x y).mulVec ∧
      Function.Surjective (physicalBlockQuotient F).mulVec ∧
      LinearMap.range (physicalRadials x y).mulVecLin =
        LinearMap.ker (physicalBlockQuotient F).mulVecLin := by
  classical
  intro F
  have H := fun g => physicalBlockChart_onto_kernel (x g) (y g) (e g) (hd g)
  refine ⟨?_,?_,?_⟩
  · intro u v huv
    funext c
    rcases c with ⟨g,c⟩
    have hp : (fun i => u ⟨g,i⟩) = fun i => v ⟨g,i⟩ :=
      (H g).1 (by
        funext j
        rcases j with ⟨i,j⟩
        rw [← physical_radials_apply, ← physical_radials_apply,huv])
    exact congrFun hp c
  · intro v
    choose z hz using fun g => (H g).2.1 (fun k => v ⟨g,k⟩)
    refine ⟨fun (i,j) => z j.1 (i,j.2),?_⟩
    funext p
    rcases p with ⟨g,k⟩
    rw [physical_quotient_apply]
    exact congrFun (hz g) k
  · apply le_antisymm
    · rintro v ⟨u,rfl⟩
      refine LinearMap.mem_ker.mpr ?_
      funext p
      rcases p with ⟨g,k⟩
      change (physicalBlockQuotient F *ᵥ (physicalRadials x y *ᵥ u)) ⟨g,k⟩ = 0
      rw [physical_quotient_apply]
      have hl : (fun j : Fin a × Fin (n g) =>
          (physicalRadials x y *ᵥ u) (j.1,⟨g,j.2⟩)) =
          (rawBlockRadials (x g) (y g))ᵀ *ᵥ (fun v => u ⟨g,v⟩) := by
        funext j
        exact physical_radials_apply x y u g j.1 j.2
      rw [hl]
      have hk : ((rawBlockRadials (x g) (y g))ᵀ *ᵥ (fun v => u ⟨g,v⟩)) ∈
          LinearMap.ker (F g).mulVecLin := by
        rw [← (H g).2.2]
        exact ⟨_,rfl⟩
      exact congrFun (LinearMap.mem_ker.mp hk) k
    · intro v hv
      have hk (g : G) : (fun j : Fin a × Fin (n g) => v (j.1,⟨g,j.2⟩)) ∈
          LinearMap.range (rawBlockRadials (x g) (y g))ᵀ.mulVecLin := by
        rw [(H g).2.2]
        refine LinearMap.mem_ker.mpr ?_
        funext k
        change (F g *ᵥ (fun (i,j) => v (i,⟨g,j⟩))) k = 0
        rw [← physical_quotient_apply]
        exact congrFun (LinearMap.mem_ker.mp hv) ⟨g,k⟩
      choose z hz using hk
      refine ⟨fun v => z v.1 v.2,?_⟩
      funext j
      rcases j with ⟨i,⟨g,j⟩⟩
      change (physicalRadials x y *ᵥ (fun v => z v.1 v.2)) (i,⟨g,j⟩) = v (i,⟨g,j⟩)
      rw [physical_radials_apply]
      exact congrFun (hz g) (i,j)

#print axioms physical_shared_chart_exact
end RectangularH3.FiveCorePoles.Cotangent
