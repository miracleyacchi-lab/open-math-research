import CoreFanActualContactQuotient370
import CoreFanNonfullFlag340

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module
noncomputable section

/-- On the same literal radial quotient, the support lies inside the
outer flag, and equality is exactly the vanishing of E−p−H. This is
not the left-relation deficit E−p−q unless q=H has been proved. -/
theorem actual_flag_support_comparison370 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let G := slices293 (fun i => eval x (f i))
    let P := range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp G.mulVecLin)
    let Z := S.dualAnnihilator
    let H := finrank ℂ (S.map R.mkQ)
    let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
    P ≤ Z ∧ G.rank + H ≤ E ∧ (G.rank + H = E ↔ P = Z) := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let G := slices293 (fun i => eval x (f i))
  let K := ker G.transpose.mulVecLin
  let d := dotProductEquiv ℂ (Fin a × Fin b)
  let P := range (d.toLinearMap.comp G.mulVecLin)
  let Z := S.dualAnnihilator
  let H := finrank ℂ (S.map R.mkQ)
  let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
  have hRK : S ≤ K := fan_actual_contact_support322 e f x hf
  have hR : R ≤ S := fan_actual_contact_contains_radial320 e f x
  have hP : P ≤ Z := by
    rintro _ ⟨v,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    change (G *ᵥ v) ⬝ᵥ w = 0
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec G v w, dotProduct_comm v]
    rw [show G.transpose *ᵥ w = 0 from LinearMap.mem_ker.mp (hRK hw),zero_dotProduct]
  have hp : finrank ℂ P = G.rank := by
    change finrank ℂ (range (d.toLinearMap.comp G.mulVecLin)) = G.rank
    rw [LinearMap.range_comp]
    exact d.finrank_map_eq _
  have hker : ker (R.mkQ.domRestrict S) = R.comap S.subtype := by
    rw [LinearMap.ker_domRestrict,Submodule.ker_mkQ]
  have hk := (R.mkQ.domRestrict S).finrank_range_add_finrank_ker
  rw [hker,(Submodule.comapSubtypeEquivOfLe hR).finrank_eq] at hk
  change finrank ℂ (range (R.mkQ.comp S.subtype)) + finrank ℂ R = finrank ℂ S at hk
  rw [LinearMap.range_comp,Submodule.range_subtype] at hk
  change H + finrank ℂ R = finrank ℂ S at hk
  have hQ := R.finrank_quotient_add_finrank
  change E + finrank ℂ R = _ at hQ
  have hZ := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  change finrank ℂ S + finrank ℂ Z = _ at hZ
  have hZH : finrank ℂ Z + H = E := by omega
  change P ≤ Z ∧ G.rank + H ≤ E ∧ (G.rank + H = E ↔ P = Z)
  refine ⟨hP,?_,?_⟩
  · have hl := Submodule.finrank_mono hP
    omega
  · constructor
    · intro h
      apply Submodule.eq_of_le_of_finrank_le hP
      omega
    · intro h
      rwa [← h, hp] at hZH

#print axioms actual_flag_support_comparison370
end
end RectangularH3.FortyEight.SmallWide
