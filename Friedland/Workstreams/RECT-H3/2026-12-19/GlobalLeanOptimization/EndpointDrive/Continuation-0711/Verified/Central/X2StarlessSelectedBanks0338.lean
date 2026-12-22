import Mathlib.Data.Matrix.ColumnRowPartitioned
import X2StarlessSelectedBasicFrame0258
import X2OrdinaryComplementBlock0258
namespace RectangularH3.X2
open LinearMap Module Submodule Matrix
variable {K E H V : Type*} [Field K] [Infinite K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Infinite K] [FiniteDimensional K E] [FiniteDimensional K H] [FiniteDimensional K V] in
private theorem sup_range_ker_of_comp_surj0338 (F : E→ₗ[K]H) (P : H→ₗ[K]V)
    (h : Function.Surjective (P.comp F)) : F.range⊔P.ker=⊤ := by
  apply top_unique
  intro x _
  obtain ⟨u,hu⟩ := h (P x)
  have hker : x-F u∈P.ker := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hu.symm
  exact Submodule.mem_sup.mpr ⟨F u,⟨u,rfl⟩,x-F u,hker,by abel⟩

/-- Selected basic frame with both physical banks valid. The actual
outgoing kernel is that of the very same quotient, not a freely supplied
auxiliary bank. -/
theorem x2_starless_selected_banks0338
    (Ui : Submodule K H) (P : H→ₗ[K] V) (W BK : Submodule K E)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hDim : finrank K (E ⧸ W)=finrank K (H ⧸ Ui))
    (hK : finrank K V≤finrank K E) (hW : finrank K W≤finrank K V)
    (hBK : finrank K BK=finrank K V) :
    ∃ F : E→ₗ[K] H, Function.Injective F ∧ Function.Surjective (P.comp F) ∧
      (Ui.mkQ.comp F).ker=W ∧ Disjoint (P.comp F).ker W ∧
      Function.Surjective ((P.comp F).comp BK.subtype) ∧
      F.range⊔Ui=⊤ ∧ F.range⊔P.ker=⊤ ∧
      (P.ker.mkQ.comp F).ker=(P.comp F).ker := by
  obtain ⟨F,hFI,hFY,hWk,hDis,hBKs⟩ := x2_starless_selected_basic_frame0258 Ui P W BK hP hDim hK hW hBK
  have hQsurj : Function.Surjective (Ui.mkQ.comp F) := by
    have hd := (Ui.mkQ.comp F).finrank_range_add_finrank_ker
    rw [hWk] at hd
    have hWq := W.finrank_quotient_add_finrank
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,←hDim]
    omega
  have hsup := sup_range_ker_of_comp_surj0338 F Ui.mkQ hQsurj
  rw [Ui.ker_mkQ] at hsup
  refine ⟨F,hFI,hFY,hWk,hDis,hBKs,hsup,sup_range_ker_of_comp_surj0338 F P hFY,?_⟩
  ext x
  change (Submodule.Quotient.mk (F x) : H ⧸ P.ker)=0 ↔ P (F x)=0
  exact Submodule.Quotient.mk_eq_zero P.ker

variable {k N A S I : Type*} [Field k]
  [Fintype N] [Fintype A] [Fintype S] [DecidableEq N] [DecidableEq (A⊕S)]

omit [Fintype N] [DecidableEq N] in
/-- Converse needed in the starless j case: Ug cannot be replaced by a
new complement, since it is the actual outgoing owner. Surjectivity
through its quotient gives a determinant with this very bank. -/
theorem x2_actual_bank_projection_det0338
    (G : Matrix N A k) (Y : Matrix N S k) (e : N≃A⊕S)
    (P : (N→k)→ₗ[k](I→k)) (hKer : P.ker=G.mulVecLin.range)
    (hY : Function.Surjective (P.comp Y.mulVecLin)) :
    ((Matrix.fromCols G Y).submatrix e.symm _root_.id).det≠0 := by
  let M := (Matrix.fromCols G Y).submatrix e.symm _root_.id
  have hsurj : Function.Surjective M.mulVec := by
    intro z
    let x : N→k := z∘e
    obtain ⟨s,hs⟩ := hY (P x)
    have hx : x-Y.mulVecLin s ∈ P.ker := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact hs.symm
    rw [hKer] at hx
    obtain ⟨a,ha⟩ := hx
    have hf : (Matrix.fromCols G Y).mulVec (Sum.elim a s)=x := by
      rw [Matrix.fromCols_mulVec_sumElim]
      change G.mulVecLin a + Y.mulVecLin s=x
      rw [ha]
      abel
    refine ⟨Sum.elim a s,?_⟩
    funext r
    change (Matrix.fromCols G Y).mulVec (Sum.elim a s) (e.symm r)=z r
    rw [hf]
    exact congrArg z (e.apply_symm_apply r)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hsurj))
#print axioms x2_starless_selected_banks0338
#print axioms x2_actual_bank_projection_det0338
end RectangularH3.X2
