import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
namespace RectangularH3.FirstAxes.SixOne
open Matrix
open scoped BigOperators

theorem literalReceiverBlockSurj {G : Type*} [Fintype G] [DecidableEq G]
    {I J : G → Type*} [∀ g,Fintype (J g)]
    (M : Matrix (Sigma I) (Sigma J) ℂ) (B : (g : G) → Matrix (I g) (J g) ℂ)
    (hM : ∀ (p : Sigma I) (q : Sigma J),
      M p q = if h : q.1 = p.1 then B p.1 p.2 (cast (congrArg J h) q.2) else 0)
    (hB : ∀ g, Function.Surjective (B g).mulVec) :
    Function.Surjective M.mulVec := by
  classical
  intro v
  choose x hx using fun g => hB g (fun i => v ⟨g,i⟩)
  refine ⟨fun p => x p.1 p.2,?_⟩
  funext ⟨g,i⟩
  simp only [Matrix.mulVec,dotProduct,hM,Fintype.sum_sigma]
  rw [Finset.sum_eq_single g]
  · simpa only [dif_pos,cast_eq,Matrix.mulVec,dotProduct] using congrFun (hx g) i
  · intro g' _ hg
    simp [hg]
  · simp

theorem receiverRank_of_selected_columns {R C S E : Type*}
    [Fintype C] [Fintype S] [Fintype E]
    (M : Matrix R C ℂ) (e : S ⊕ E ≃ C)
    (hsel : Function.Surjective (M.submatrix id (e ∘ Sum.inl)).mulVec) :
    Function.Surjective M.mulVec := by
  intro t
  obtain ⟨v,hv⟩ := hsel t
  let w : (S ⊕ E) → ℂ := Sum.elim v 0
  refine ⟨w ∘ e.symm,?_⟩
  funext i
  simp only [Matrix.mulVec,dotProduct,Function.comp_apply]
  rw [← e.sum_comp (fun c => M i c * w (e.symm c))]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,
    Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  exact congrFun hv i
end RectangularH3.FirstAxes.SixOne
