import CoreFanPhysicalCross320
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Removing the two own gauge coordinates costs no quotient direction:
their image is a multiple of the same literal radial cell. -/
theorem physical_low_gauge_finrank322 (p : U) (q : V)
    (R S : Submodule ℂ (U → V → ℂ)) (hRS : R ≤ S)
    (hOwn : (fun u v => if p=u ∧ q=v then (1:ℂ) else 0) ∈ R) :
    finrank ℂ ↥(S.map R.mkQ ⊓ (range (literalCrossMap320 p q)).map R.mkQ) ≤
      finrank ℂ ↥(literalCrossDomain320 p q S) := by
  let B := literalCrossDomain320 p q S
  let B' := S.map R.mkQ ⊓ (range (literalCrossMap320 p q)).map R.mkQ
  let F := R.mkQ.comp ((literalCrossMap320 p q).comp B.subtype)
  have hFB : ∀ z, F z ∈ B' := by
    intro z
    exact ⟨⟨_,z.property.1.1,rfl⟩,⟨_,⟨z.val,rfl⟩,rfl⟩⟩
  let G := F.codRestrict B' hFB
  refine LinearMap.finrank_le_finrank_of_surjective (f := G) ?_
  intro v
  obtain ⟨s,hs,hsv⟩ := v.property.1
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := v.property.2
  have hsz : s - literalCrossMap320 p q z ∈ R := by
    rw [← Submodule.ker_mkQ R,LinearMap.mem_ker,map_sub,hsv,hz,sub_self]
  have hzS : literalCrossMap320 p q z ∈ S := by
    simpa only [sub_sub_cancel] using S.sub_mem hs (hRS hsz)
  let z' := (z.1 - z.1 p • Pi.single p 1,z.2 - z.2 q • Pi.single q 1)
  have hdiff : literalCrossMap320 p q z - literalCrossMap320 p q z' =
      (z.1 p + z.2 q) • (fun u v => if p=u ∧ q=v then (1:ℂ) else 0) := by
    funext u v
    by_cases hu : p=u <;> by_cases hv : q=v <;>
      (simp [literalCrossMap320,z',hu,hv,eq_comm] <;> ring)
  have hr : literalCrossMap320 p q z - literalCrossMap320 p q z' ∈ R := by
    rw [hdiff]
    exact R.smul_mem _ hOwn
  have hz'S : literalCrossMap320 p q z' ∈ S := by
    simpa only [sub_sub_cancel] using S.sub_mem hzS (hRS hr)
  have hB : z' ∈ B := by
    refine ⟨⟨hz'S,mem_ker.mpr ?_⟩,mem_ker.mpr ?_⟩
    · change z'.1 p = 0
      simp [z']
    · change z'.2 q = 0
      simp [z']
  refine ⟨⟨z',hB⟩,Subtype.ext ?_⟩
  change R.mkQ (literalCrossMap320 p q z') = v.val
  have he : R.mkQ (literalCrossMap320 p q z - literalCrossMap320 p q z') = 0 := by
    rw [← mem_ker,Submodule.ker_mkQ]
    exact hr
  rw [map_sub,sub_eq_zero] at he
  exact he.symm.trans hz

#print axioms physical_low_gauge_finrank322
end
end RectangularH3.FortyEight.SmallWide
