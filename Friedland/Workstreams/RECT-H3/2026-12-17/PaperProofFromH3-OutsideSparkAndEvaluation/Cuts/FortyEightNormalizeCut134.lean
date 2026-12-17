import FortyEightRowMinor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Normalize a genuine cut subspace in its prescribed parent basis,
over an arbitrary coefficient field. No cut is required to be
generic or independent from any evaluation position. -/
namespace RectangularH3.FortyEight
open Matrix Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {q d : ℕ}

theorem coordinate_space_chart134 (U : Submodule K (Fin q → K))
    (hd : finrank K U = d) :
    ∃ (p : Fin d ↪ Fin q) (Y : Matrix (Fin q) (Fin d) K),
      Y.submatrix p id = 1 ∧
      LinearMap.range Y.mulVecLin = U := by
  classical
  let b := Module.finBasisOfFinrankEq K U hd
  let M : Matrix (Fin q) (Fin d) K := Matrix.of (fun i j => (b j).val i)
  have hi : LinearIndependent K M.col :=
    b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  obtain ⟨p,hp⟩ := nonzero_row_minor M hi
  let B := M.submatrix p id
  let R := B⁻¹
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hp
  have hBR : B*R=1 := Matrix.mul_nonsing_inv _ hB
  have hRB : R*B=1 := Matrix.nonsing_inv_mul _ hB
  have hM : LinearMap.range M.mulVecLin = U := by
    rw [range_mulVecLin]
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (b j).property
    · intro x hx
      let c : Fin d → K := (b.repr ⟨x,hx⟩)
      apply (Submodule.mem_span_range_iff_exists_fun K).mpr
      refine ⟨c,?_⟩
      change (∑ i, c i • (b i).val) = x
      have hh := congrArg (fun u : U => u.val) (b.sum_repr ⟨x,hx⟩)
      simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using hh
  refine ⟨p,M*R,?_,?_⟩
  · rw [Matrix.submatrix_mul M R p id id Function.bijective_id,Matrix.submatrix_id_id]
    exact hBR
  rw [←hM]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨R.mulVec u,?_⟩
    change M.mulVec (R.mulVec u) = (M*R).mulVec u
    exact Matrix.mulVec_mulVec _ _ _
  · rintro ⟨u,rfl⟩
    refine ⟨B.mulVec u,?_⟩
    change (M*R).mulVec (B.mulVec u) = M.mulVec u
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hRB,Matrix.mul_one]

theorem cut_frame134 (f : Fin q → V) (hf : LinearIndependent K f)
    (D : Submodule K V) (hD : D ≤ span K (Set.range f)) (hd : finrank K D = d) :
    ∃ (p : Fin d ↪ Fin q) (Y : Matrix (Fin q) (Fin d) K),
      Y.submatrix p id = 1 ∧ D = span K (Set.range (fun j => ∑ i, Y i j • f i)) := by
  let F := Fintype.linearCombination K f
  have hi : Function.Injective F := hf.fintypeLinearCombination_injective
  let C := D.comap F
  have hC : C.map F = D := by
    apply Submodule.map_comap_eq_self
    apply hD.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    unfold F
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hn : finrank K C = d :=
    (Submodule.equivMapOfInjective F hi C).finrank_eq.trans (by rw [hC]; exact hd)
  obtain ⟨p,Y,hp,hY⟩ := coordinate_space_chart134 C hn
  refine ⟨p,Y,hp,?_⟩
  rw [←hC,← hY,Matrix.range_mulVecLin,Submodule.map_span,← Set.range_comp]
  rfl

#print axioms coordinate_space_chart134
#print axioms cut_frame134
end
end RectangularH3.FortyEight
