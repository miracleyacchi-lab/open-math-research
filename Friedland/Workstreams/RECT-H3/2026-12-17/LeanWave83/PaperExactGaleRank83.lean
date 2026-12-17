import PaperGaleLiftRank83
import Mathlib.Tactic.Ring

/-! The paper's exact supported-motion rank formula for the actual lift
map after its range and intersection hypotheses have been established. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped BigOperators
variable {K V I H : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I] [Fintype H]

theorem exact_gale_rank83 (G : Matrix H I K) (P : Submodule K V)
    (Klabel : I → Submodule K V) (c w : ℕ)
    (hc : c ≤ Fintype.card I) (hw : w ≤ finrank K P)
    (hsize : Fintype.card H = Fintype.card I-c)
    (hinter : ∀ i, finrank K (Klabel i ⊓ P : Submodule K V) = finrank K P-w)
    (hP : Submodule.pi Set.univ (fun _ : H => P) ≤ LinearMap.range (galeLabels83 G Klabel)) :
    finrank K (LinearMap.range ((quotientLabels83 P Klabel).domRestrict
      (galeSupported83 G P Klabel))) + c*finrank K P =
      finrank K (LinearMap.ker (galeLabels83 G Klabel)) + Fintype.card I*w := by
  have h := gale_lift_projection_rank83 G P Klabel hP
  simp only [hinter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,hsize] at h
  have hL : Fintype.card I*(finrank K P-w)+Fintype.card I*w =
      Fintype.card I*finrank K P := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hw]
  have hR : (Fintype.card I-c)*finrank K P+c*finrank K P =
      Fintype.card I*finrank K P := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hc]
  omega

#print axioms exact_gale_rank83
end RectangularH3.Paper
