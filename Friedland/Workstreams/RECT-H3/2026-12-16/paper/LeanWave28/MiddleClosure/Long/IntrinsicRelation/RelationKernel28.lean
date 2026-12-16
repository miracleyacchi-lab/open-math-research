import RelationSpark28
import FortyEightOutside25

/-! The full relation space is canonical; no choice of bases varying
    rationally with the marks and no independent outside coefficients
    are assumed. The projected lift dimension gives enough relations. -/
namespace RectangularH3.FortyEight
open Matrix Module Set
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {r N H ρ p : ℕ}

theorem quotient_above28 (S Q : Submodule K V) (hle : Q ≤ S) :
    finrank K (S.map Q.mkQ) + finrank K Q = finrank K S := by
  have h := (Q.mkQ.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_of_le_right hle] at h
  exact h

def fullRelations28 (Q : Submodule K V) (X : Fin p → V) (R : Fin N → V) :
    Submodule K (Fin N → K) :=
  let U := Q ⊔ Submodule.span K (range X)
  LinearMap.ker (U.mkQ.comp (Fintype.linearCombination K R))

theorem relation_dimension28 (S Q : Submodule K V) (X : Fin p → V) (R : Fin N → V)
    (hS : finrank K S = r+H) (hQ : Q ≤ S) (hd : r ≤ N + finrank K Q)
    (hR : ∀ i, R i ∈ S) (hX : ∀ l, X l ∈ S)
    (hi : LinearIndependent K (fun l => Q.mkQ (X l))) (hp : H + ρ ≤ p) :
    ρ ≤ finrank K (fullRelations28 Q X R) := by
  let U := Q ⊔ Submodule.span K (range X)
  have hu : U ≤ S := sup_le hQ (Submodule.span_le.mpr (by
    rintro _ ⟨l,rfl⟩
    exact hX l))
  have hdim : p ≤ finrank K (U.map Q.mkQ) := by
    have he : Submodule.span K (range (fun l => Q.mkQ (X l))) ≤ U.map Q.mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      exact Submodule.mem_map.mpr ⟨X l,
        (show Submodule.span K (range X) ≤ U from le_sup_right)
          (Submodule.subset_span (mem_range_self l)),rfl⟩
    simpa only [finrank_span_eq_card hi,Fintype.card_fin] using Submodule.finrank_mono he
  let F := U.mkQ.comp (Fintype.linearCombination K R)
  have hf : LinearMap.range F ≤ S.map U.mkQ := by
    unfold F
    rw [LinearMap.range_comp,Fintype.range_linearCombination]
    apply Submodule.map_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hR i
  have hs := quotient_above28 S U hu
  have hq := quotient_above28 U Q le_sup_left
  have hbound := Submodule.finrank_mono hf
  have hdF := F.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hdF
  change ρ ≤ finrank K (LinearMap.ker F)
  omega

omit [FiniteDimensional K V] in
theorem relation_equations28 (Q : Submodule K V) (X : Fin p → V) (R : Fin N → V)
    (v : Fin N → K) (hv : v ∈ fullRelations28 Q X R) :
    ∃ y : Fin p → K, (∑ i, v i • R i) - ∑ l, y l • X l ∈ Q := by
  let U := Q ⊔ Submodule.span K (range X)
  have hU : (∑ i, v i • R i) ∈ U :=
    (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.mem_ker.mp hv)
  obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp hU
  rw [← Fintype.range_linearCombination] at hw
  obtain ⟨y,rfl⟩ := hw
  refine ⟨y,?_⟩
  rw [← he,Fintype.linearCombination_apply,add_sub_cancel_right]
  exact hz

#print axioms quotient_above28
#print axioms relation_dimension28
#print axioms relation_equations28
end
end RectangularH3.FortyEight
