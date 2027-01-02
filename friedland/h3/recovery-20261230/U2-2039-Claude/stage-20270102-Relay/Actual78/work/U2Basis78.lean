import U2Images78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 920000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {d r : ℕ}

def lastIndex (hr:r≤d) (k:Fin r) : Fin d := ⟨d-r+k.val,by omega⟩

/-- The last r vectors in a single ordered basis are a section of the
special image, while all earlier vectors are in its kernel. -/
theorem ordered_basis (F:X →ₗ[ℂ] Y) (size:finrank ℂ X=d)
    (rank:finrank ℂ ↥F.range=r) (hr:r≤d) :
    ∃ w:Basis (Fin d) ℂ X, (∀ i:Fin d, i.val<d-r → F (w i)=0) ∧
      LinearIndependent ℂ (fun j:Fin r => F (w (lastIndex hr j))) := by
  obtain ⟨J,hJ⟩:=F.ker.exists_isCompl
  have d1:=F.finrank_range_add_finrank_ker
  have d2:=finrank_add_eq_of_isCompl hJ
  let L:=finBasisOfFinrankEq ℂ ↥F.ker (show finrank ℂ ↥F.ker=d-r by omega)
  let R:=finBasisOfFinrankEq ℂ ↥J (show finrank ℂ ↥J=r by omega)
  let w:Basis (Fin (d-r) ⊕ Fin r) ℂ X:=(L.prod R).map (F.ker.prodEquivOfIsCompl J hJ)
  let e:Fin (d-r) ⊕ Fin r ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  let B:=w.reindex e
  have eq (j:Fin (d-r) ⊕ Fin r) : B (e j)=w j := by simp [B]
  refine ⟨B,?_,?_⟩
  · intro i hi
    let t:Fin (d-r):=⟨i.val,hi⟩
    have a:e (.inl t)=i := by
      apply Fin.ext
      simp [e,t]
    rw [←a,eq]
    have l:w (.inl t)=(L t).val := by
      simp [w]
    rw [l]
    exact (L t).property
  have rgt (i:Fin r) : B (lastIndex hr i)=(R i).val := by
    have a:e (.inr i)=lastIndex hr i := by
      apply Fin.ext
      simp [e,lastIndex]
    rw [←a,eq]
    simp [w]
  simp_rw [rgt]
  have inj:Function.Injective (F.domRestrict J) :=
    LinearMap.injective_domRestrict_iff.mpr hJ.disjoint.symm
  exact R.linearIndependent.map' (F.domRestrict J) (LinearMap.ker_eq_bot.mpr inj)

#print axioms ordered_basis
end
end RectangularH3.U2Jan.High77
