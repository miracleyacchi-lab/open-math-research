import FortyEightPlaneChart
import FortyEightProducts

/-! Basis-normalized cuts in the *prescribed* parent coordinates. No
    general position, disjointness or independence of the cuts is required. -/
namespace RectangularH3.FortyEight
open Module Matrix Set
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {q l : ℕ}

theorem cut_frame27 (f : Fin q → V) (hf : LinearIndependent ℂ f)
    (C : Submodule ℂ V) (hC : C ≤ Submodule.span ℂ (range f))
    (hl : finrank ℂ C = l) :
    ∃ (t : Fin l ↪ Fin q) (Y : Matrix (Fin q) (Fin l) ℂ),
      Y.submatrix t id = 1 ∧ C = Submodule.span ℂ (range fun j => ∑ i, Y i j • f i) := by
  let F := Fintype.linearCombination ℂ f
  have hinj : Function.Injective F := hf.fintypeLinearCombination_injective
  let D := C.comap F
  have hs : D.map F = C := by
    change (C.comap F).map F = C
    apply Submodule.map_comap_eq_self
    apply hC.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    unfold F
    rw [Fintype.linearCombination_apply_single,one_smul]
  have hd : finrank ℂ D = l :=
    (Submodule.equivMapOfInjective F hinj D).finrank_eq.trans (by rw [hs]; exact hl)
  obtain ⟨t,Y,ht,_,he⟩ := plane_chart D hd
  rw [chart_kernel t Y ht,Matrix.range_mulVecLin] at he
  refine ⟨t,Matrix.of Y,ht,?_⟩
  rw [← hs,← he,Submodule.map_span,← Set.range_comp]
  rfl

#print axioms cut_frame27
end RectangularH3.FortyEight
