import X2NearFirstFactorRoster1237
import X2PrimaryIncidence0857

namespace RectangularH3.X2
open Submodule LinearMap
open scoped BigOperators
variable {K G : Type*} [Field K] {B T : G → Type*}
  [∀ u, Fintype (B u)] [∀ u, Fintype (T u)] {b r : ℕ}

/-- Construct all actual owner-basis columns on the one original roster.
Unused original labels keep their original second factor; later next
owner reads never overwrite a column previously used by another owner. -/
theorem x2_one_original_owner_table1328
    (U : G → Submodule K (Fin b → K))
    (F : ∀ g, (B g ⊕ T g → K) ≃ₗ[K] U g)
    (site : (Σ g, B g ⊕ T g) ↪ Fin r) (y₀ : Fin r → Fin b → K) :
    ∃ y : Fin r → Fin b → K,
      (∀ pt, pt ∉ Set.range site → y pt = y₀ pt) ∧
      ∀ g, Fintype.linearCombination K (fun l => y (site ⟨g,l⟩)) =
          (U g).subtype.comp (F g).toLinearMap := by
  classical
  let J (g : G) := (U g).subtype.comp (F g).toLinearMap
  let cols (ix : Σ g, B g ⊕ T g) := J ix.1 (Pi.single ix.2 1)
  let y := Function.extend site cols y₀
  refine ⟨y,fun pt hp => Function.extend_apply' _ _ _ hp,?_⟩
  intro g
  apply (Pi.basisFun K (B g ⊕ T g)).ext
  intro l
  rw [Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul]
  exact site.injective.extend_apply cols y₀ ⟨g,l⟩

/-- For each actual basic coefficient belonging to the original
next-owner kernel, build actual compensating coefficients on that next
owner's unchanged marked frame. All owners use a single table y. -/
theorem x2_original_owner_table_cancellation1328
    (U : G → Submodule K (Fin b → K))
    (F : ∀ g, (B g ⊕ T g → K) ≃ₗ[K] U g)
    (site : (Σ g, B g ⊕ T g) ↪ Fin r) (next : G → G)
    (y : Fin r → Fin b → K)
    (hY : ∀ g, Fintype.linearCombination K (fun l => y (site ⟨g,l⟩)) =
          (U g).subtype.comp (F g).toLinearMap)
    {L : G → Type*} (w : ∀ g, L g → B g → K)
    (hW : ∀ g l, Sum.elim (w g l) (fun _ => 0) ∈
      ((U (next g)).mkQ.comp ((U g).subtype.comp (F g).toLinearMap)).ker) :
    ∃ v : ∀ g, L g → B (next g) ⊕ T (next g) → K,
      ∀ g l i, (∑ j, w g l j * y (site ⟨g,.inl j⟩) i) +
        (∑ j, v g l j * y (site ⟨next g,j⟩) i) = 0 := by
  classical
  let J (g : G) := (U g).subtype.comp (F g).toLinearMap
  let W (g : G) (l : L g) : B g ⊕ T g → K := Sum.elim (w g l) (fun _ => 0)
  have ht (g) (l) : J g (W g l) ∈ U (next g) := by
    rw [← (U (next g)).ker_mkQ]
    exact hW g l
  let v (g : G) (l : L g) := (F (next g)).symm ⟨-(J g (W g l)),(U (next g)).neg_mem (ht g l)⟩
  refine ⟨v,?_⟩
  intro g l i
  have h₁ := congrFun (congrArg (fun P : (B g ⊕ T g → K) →ₗ[K] (Fin b → K) => P (W g l)) (hY g)) i
  have h₂ := congrFun (congrArg (fun P : (B (next g) ⊕ T (next g) → K) →ₗ[K] (Fin b → K) => P (v g l))
    (hY (next g))) i
  change (Fintype.linearCombination K (fun j => y (site ⟨g,j⟩)) (W g l)) i =
    J g (W g l) i at h₁
  change (Fintype.linearCombination K (fun j => y (site ⟨next g,j⟩)) (v g l)) i =
    J (next g) (v g l) i at h₂
  simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h₁ h₂
  rw [Fintype.sum_sum_type] at h₁
  simp only [W,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero] at h₁
  have hneg : J (next g) (v g l) = -(J g (W g l)) :=
    congrArg Subtype.val ((F (next g)).apply_symm_apply _)
  rw [h₁,h₂,hneg,Pi.neg_apply,add_neg_cancel]

#print axioms x2_one_original_owner_table1328
#print axioms x2_original_owner_table_cancellation1328
end RectangularH3.X2
