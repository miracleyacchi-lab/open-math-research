import G29OneTargetAugment
import G29OneTargetLocal
import G29OneTargetColumnMap

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

theorem choose_actual_donor_with_propagation {I J W B Q A : Type*}
    [Fintype I] [Fintype J] [Fintype W] [Fintype A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup Q] [Module ℂ Q] {k : Nat}
    (P : B →ₗ[ℂ] (Fin k → ℂ)) (qn : B →ₗ[ℂ] Q)
    (Yn : J → B) (Y : I → B)
    (hn : ∀ j, qn (Yn j)=0)
    (hs : Function.Surjective (fun w => P (columnMap Yn w)))
    (n m : A → Nat) (old : ∀ a, Fin (n a) → Fin k → ℂ)
    (coef : ∀ a, Fin (m a) → I → ℂ)
    (ho : ∀ a, LinearIndependent ℂ (old a))
    (hc : ∀ a, LinearIndependent ℂ (coef a))
    (hfit : ∀ a, n a+m a≤k)
    (S : Matrix I (Fin k) ℂ) (hS : Function.Injective S.mulVec)
    (N : Matrix I W ℂ) (hN : Function.Injective N.mulVec)
    (hNk : Fintype.card W≤k)
    (hkernel : ∀ x, qn (columnMap Y x)=0 → ∃ w, N.mulVec w=x) :
    ∃ Y' : I → B, (∀ i, qn (Y' i)=qn (Y i)) ∧
      Function.Injective (columnMap Y') ∧
      Function.Surjective (fun w => P (columnMap Y' w)) ∧
      ∀ a, LinearIndependent ℂ (Fin.append (old a)
        (fun j => P (columnMap Y' (coef a j)))) := by
  obtain ⟨q,hq⟩ := (donor_chart_with_propagation n m old coef ho hc hfit S hS N hN hNk).ex
  obtain ⟨Y',hF,hP⟩ :=
    adjust_columns_preserving_next P qn Yn Y (fun i l => q (i,l)) hn hs
  have eP (x : I → ℂ) : P (columnMap Y' x) = (imageMatrix q).mulVec x := by
    rw [columnMap_eq_mulVec]
    congr 1
    funext l i
    exact congrFun (hP i) l
  have eF (x : I → ℂ) : qn (columnMap Y' x) = qn (columnMap Y x) := by
    simp [columnMap, hF]
  refine ⟨Y',hF,?_,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : columnMap Y' x = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨w,hw⟩ := hkernel x (by rw [←eF, hx', map_zero])
    have hz : (imageMatrix q * N).mulVec w = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, ←eP, hx', map_zero]
    have hw0 := hq.2.2 (hz.trans ((imageMatrix q*N).mulVec_zero).symm)
    rwa [hw0, Matrix.mulVec_zero, eq_comm] at hw
  · simpa only [eP] using hq.2.1
  · intro a
    simpa only [eP] using hq.1 a

#print axioms choose_actual_donor_with_propagation
end RectangularH3.G29OneTarget
