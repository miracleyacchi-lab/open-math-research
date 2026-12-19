import CoreFanCoefficientPhysicalWidth509
import CoreFanActualContactRank370
import CoreFanQuotientTangent316

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
noncomputable section

set_option maxHeartbeats 1200000 in
/-- The actual old-support restriction has rank at most the full
coefficient width. In the second-seam range this forces nullity ≥ 2
without assuming the support equals the whole coefficient space. -/
theorem actual_old_rank_physical_bound517 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r)
    (hx : ∃ x₀, (literalMarkOf294 (x ∘ e)).x i x₀ ≠ 0)
    (hy : ∃ y₀, (literalMarkOf294 (x ∘ e)).y i y₀ ≠ 0)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun p => eval x (f p))=0)
    (hc : L a b+2≤c) :
    let G := slices293 (fun p => eval x (f p))
    let S := extendedContact308 e f x
    let R := rawRadialSpan313 (x ∘ e)
    let T := rawPairTangent313 (x ∘ e) i
    finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ L a b ∧
    2≤finrank ℂ (ker (fixedPairMatrix364 (literalMarkOf294 (x ∘ e)) i*G).mulVecLin) := by
  classical
  dsimp only
  let Z := actualCoefficient460 e f x
  let u := x ∘ e
  let m := literalMarkOf294 u
  let G := slices293 (fun p => eval x (f p))
  let S := extendedContact308 e f x
  let R := rawRadialSpan313 u
  let T := rawPairTangent313 u i
  let w := finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype))
  let Q := fixedPairMatrix364 m i
  let F := Q.mulVecLin.domRestrict (Z ∅)
  obtain ⟨x₀,hx₀⟩ := hx
  obtain ⟨y₀,hy₀⟩ := hy
  have hT := fan_quotient_pair_tangent_le316 u i x₀ y₀ hx₀ hy₀
  have hD := fan_contact_intersection_of_width315 (S.map R.mkQ) (T.map R.mkQ)
  change w + _ = finrank ℂ (T.map R.mkQ) at hD
  have hw : w≤L a b := by
    change finrank ℂ (T.map R.mkQ) ≤ L a b at hT
    omega
  have hh := actual_coefficient_physical_width509 e f x i
  change finrank ℂ (Z {i})+w=finrank ℂ (Z ∅) at hh
  have hEq : Z {i} = Z ∅ ⊓ ker Q.mulVecLin := by
    change actualCoefficient460 e f x (insert i ∅) = _
    exact actual_coefficient_insert482 e f x ∅ i
  have hi : Z {i} ≤ Z ∅ := hEq ▸ inf_le_left
  have hKer : ker F = (Z {i}).comap (Z ∅).subtype := by
    rw [show F = Q.mulVecLin.domRestrict (Z ∅) from rfl,LinearMap.ker_domRestrict,hEq,
      Submodule.comap_inf,Submodule.comap_subtype_self,top_inf_eq]
  have hF := F.finrank_range_add_finrank_ker
  rw [hKer,(Submodule.comapSubtypeEquivOfLe hi).finrank_eq] at hF
  have hFw : finrank ℂ (range F)=w := by omega
  have hP := (actual_flag_support_comparison370 e f x hf).1
  have hInc (v : Fin c → ℂ) : G.mulVecLin v ∈ Z ∅ := by
    change G.mulVecLin v ∈ actualCoefficient460 e f x ∅
    rw [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
    exact ⟨hP ⟨v,rfl⟩,fun j => (Finset.notMem_empty _ j.property).elim⟩
  have hLe : range (Q*G).mulVecLin ≤ range F := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨G.mulVecLin v,hInc v⟩,by rw [Matrix.mulVecLin_mul]; rfl⟩
  have hRank := (Q*G).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hRank
  have hL := Submodule.finrank_mono hLe
  rw [hFw] at hL
  refine ⟨hw,?_⟩
  change 2≤finrank ℂ (ker (Q*G).mulVecLin)
  omega

#print axioms actual_old_rank_physical_bound517
end
end RectangularH3.FortyEight.SmallWide
