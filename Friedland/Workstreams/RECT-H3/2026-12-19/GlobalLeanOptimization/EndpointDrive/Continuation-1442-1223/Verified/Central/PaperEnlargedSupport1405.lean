import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.PaperPencil
open Module LinearMap
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {I : Type*}

/-- Actual paper 7.58 S_i and Z from the original T_i and P₀.
The enlargement does not introduce independent flag coordinates. -/
def paperS1405 (T : I→Submodule ℂ V) (P₀ : Submodule ℂ (Dual ℂ V)) :
    I→Submodule ℂ V := fun i=>T i⊓P₀.dualCoannihilator

def paperZ1405 (T : I→Submodule ℂ V) (P₀ : Submodule ℂ (Dual ℂ V)) :
    Submodule ℂ (Dual ℂ V) := (⨆ i, paperS1405 T P₀ i).dualAnnihilator

omit [FiniteDimensional ℂ V] in
theorem paper_enlargement_same_intersection1405
    (T : I→Submodule ℂ V) (P₀ : Submodule ℂ (Dual ℂ V)) :
    P₀≤paperZ1405 T P₀ ∧
    ∀ i, T i⊓(paperZ1405 T P₀).dualCoannihilator=paperS1405 T P₀ i := by
  have hsum : (⨆ i, paperS1405 T P₀ i)≤P₀.dualCoannihilator :=
    iSup_le fun i=>inf_le_right
  have hP : P₀≤paperZ1405 T P₀ :=
    Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mpr hsum
  refine ⟨hP,fun i=>?_⟩
  have hZ : (paperZ1405 T P₀).dualCoannihilator=⨆ i,paperS1405 T P₀ i :=
    Subspace.dualAnnihilator_dualCoannihilator_eq
  rw [hZ]
  apply le_antisymm
  · apply le_inf inf_le_left
    exact inf_le_right.trans hsum
  · exact le_inf inf_le_left (le_iSup (paperS1405 T P₀) i)

/-- The same literal restriction of a dual subspace to T_i. Its
left and right annihilators give the two rank/nullity identities;
no rank equalities are imposed on unrelated spaces. -/
theorem paper_restriction_dual_dimensions1405
    (P : Submodule ℂ (Dual ℂ V)) (T : Submodule ℂ V) :
    let A := T.dualRestrict.comp P.subtype
    finrank ℂ (LinearMap.range A)+finrank ℂ (P⊓T.dualAnnihilator : Submodule ℂ (Dual ℂ V))=finrank ℂ P ∧
    finrank ℂ (LinearMap.range A)+finrank ℂ (T⊓P.dualCoannihilator : Submodule ℂ V)=finrank ℂ T := by
  classical
  dsimp only
  let A := T.dualRestrict.comp P.subtype
  have hk : LinearMap.ker A=(P⊓T.dualAnnihilator).comap P.subtype := by
    ext x
    change T.dualRestrict x.val=0 ↔ x.val∈P⊓T.dualAnnihilator
    rw [←LinearMap.mem_ker,T.dualRestrict_ker_eq_dualAnnihilator]
    simp [x.property]
  have he := (Submodule.comapSubtypeEquivOfLe (inf_le_left : P⊓T.dualAnnihilator≤P)).finrank_eq
  have h1 := A.finrank_range_add_finrank_ker
  have hkdim := congrArg (fun S : Submodule ℂ P=>finrank ℂ S) hk
  rw [hkdim,he] at h1
  have hc : (LinearMap.range A).dualCoannihilator=(T⊓P.dualCoannihilator).comap T.subtype := by
    ext x
    rw [Submodule.mem_dualCoannihilator,Submodule.mem_comap,Submodule.mem_inf]
    constructor
    · intro hx
      refine ⟨x.property,?_⟩
      rw [Submodule.mem_dualCoannihilator]
      intro φ hφ
      exact hx (A ⟨φ,hφ⟩) ⟨_,rfl⟩
    · rintro ⟨_,hx⟩ φ ⟨y,rfl⟩
      exact ((Submodule.mem_dualCoannihilator x.val).mp hx) y.val y.property
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range A)
  have hd := congrArg (fun S : Submodule ℂ T=>finrank ℂ S) hc
  have hde := (Submodule.comapSubtypeEquivOfLe (inf_le_left : T⊓P.dualCoannihilator≤T)).finrank_eq
  rw [hd,hde] at h2
  exact ⟨h1,h2⟩

/-- V24 (48): the very enlargement Z preserves the restriction rank
w on each original T_i and gives g=p-w, m=L-w. Its dimension p
is NOT assumed to be bounded by c. -/
theorem paper_enlarged_support_rank1405
    (T : I→Submodule ℂ V) (P₀ : Submodule ℂ (Dual ℂ V)) (i : I) :
    let Z := paperZ1405 T P₀
    let w := finrank ℂ (LinearMap.range ((T i).dualRestrict.comp P₀.subtype))
    finrank ℂ (LinearMap.range ((T i).dualRestrict.comp Z.subtype))=w ∧
      finrank ℂ (Z⊓(T i).dualAnnihilator : Submodule ℂ (Dual ℂ V))+w=finrank ℂ Z ∧
      finrank ℂ (paperS1405 T P₀ i)+w=finrank ℂ (T i) := by
  dsimp only
  have hi := (paper_enlargement_same_intersection1405 T P₀).2 i
  obtain ⟨hZ1,hZ2⟩ := paper_restriction_dual_dimensions1405 (paperZ1405 T P₀) (T i)
  obtain ⟨_,hP⟩ := paper_restriction_dual_dimensions1405 P₀ (T i)
  rw [hi] at hZ2
  change _+finrank ℂ (paperS1405 T P₀ i)=_ at hP
  have hw : finrank ℂ (LinearMap.range ((T i).dualRestrict.comp (paperZ1405 T P₀).subtype)) =
      finrank ℂ (LinearMap.range ((T i).dualRestrict.comp P₀.subtype)) :=
    Nat.add_right_cancel (hZ2.trans hP.symm)
  refine ⟨hw,?_,Nat.add_comm _ _ |>.trans hP⟩
  rw [←hw,Nat.add_comm]
  exact hZ1

#print axioms paper_enlargement_same_intersection1405
#print axioms paper_restriction_dual_dimensions1405
#print axioms paper_enlarged_support_rank1405
end
end RectangularH3.PaperPencil
