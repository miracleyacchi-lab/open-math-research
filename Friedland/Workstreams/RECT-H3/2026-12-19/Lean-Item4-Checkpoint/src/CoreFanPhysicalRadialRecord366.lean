import CoreFanPhysicalRecord323

/-! In the normalized physical record, any selected-radial correction
is diagonal. Thus an already independent family of literal gauged cross
columns remains independent in the original radial quotient whenever
outside corrections are absent. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped BigOperators

def physicalSelectedRadial366 {I U V : Type*} [DecidableEq U] [DecidableEq V]
    (p : I ↪ U) (q : I ↪ V) (i : I) : U → V → ℂ :=
  fun u v => if u=p i ∧ v=q i then 1 else 0

theorem fan_physical_record_quotient_independent366
    {I J U V : Type*} [Fintype I] [Fintype J] [DecidableEq U] [DecidableEq V]
    (p : I ↪ U) (q : I ↪ V) (R : Submodule ℂ (U → V → ℂ))
    (b : J → U → V → ℂ) (hb : LinearIndependent ℂ b)
    (hRecord : ∀ j, b j ∈ physicalCellRecord323 p q)
    (hNoOutside : ∀ z ∈ Submodule.span ℂ (Set.range b), z ∈ R →
      ∃ s : I → ℂ, z = ∑ i, s i • physicalSelectedRadial366 p q i) :
    LinearIndependent ℂ (fun i => R.mkQ (b i)) := by
  classical
  apply hb.map
  rw [Submodule.ker_mkQ,Submodule.disjoint_def]
  intro z hz hR
  have hSub : Submodule.span ℂ (Set.range b)≤physicalCellRecord323 p q :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hRecord j)
  have hDiag := (hSub hz).2
  obtain ⟨s,hs⟩ := hNoOutside z hz hR
  have h0 (i : I) : s i = 0 := by
    have he := congrFun (congrFun hs (p i)) (q i)
    rw [hDiag i] at he
    simpa [Finset.sum_apply,physicalSelectedRadial366,p.injective.eq_iff,q.injective.eq_iff,
      mul_ite,eq_comm] using he.symm
  simp [hs,h0]

#print axioms fan_physical_record_quotient_independent366
end RectangularH3.FortyEight.SmallWide
