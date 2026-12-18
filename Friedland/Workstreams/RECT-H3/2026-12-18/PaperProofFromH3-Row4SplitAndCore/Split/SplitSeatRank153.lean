import SplitReceiverStep153
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.SmallWide.SplitReverse153

open Matrix MvPolynomial Submodule Module
noncomputable section

theorem add_slot_rank {F X V : Type*} [Field F]
    [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S : Submodule F V) (f : X →ₗ[F] V)
    (h : Function.Injective (S.mkQ.comp f)) :
    finrank F (S ⊔ f.range : Submodule F V) = finrank F S + finrank F X := by
  have disj : Disjoint S f.range := by
    rw [Submodule.disjoint_def]
    rintro y hy ⟨x,rfl⟩
    have hh : (S.mkQ.comp f) x = (S.mkQ.comp f) 0 := by
      rw [map_zero]
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr hy
    simp [h hh]
  have hdim := S.finrank_sup_add_finrank_inf_eq f.range
  have hf : Function.Injective f := fun _ _ hxy => h (congrArg S.mkQ hxy)
  rw [disj.eq_bot,finrank_bot,add_zero,LinearMap.finrank_range_of_inj hf] at hdim
  exact hdim

/-- Coordinate-free slot capacity test for reverse conditioning. Output
dimensions go up exactly by the number of this owner's actual coefficients;
the same raw owner works for every slot. -/
theorem reverse_owner_slot_rank_step
    {F M T I K G : Type*} [Field F] [Infinite F]
    [AddCommGroup M] [Module F M] [AddCommGroup T] [Module F T]
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype G]
    {J : G → Type*} [∀ g,Fintype (J g)]
    (U : Submodule F M) (A : M →ₗ[F] T) (B : M →ₗ[F] (K → F))
    (hA : A.comp U.subtype = 0) (hB : Function.Surjective (B.comp U.subtype))
    (Y₀ : (I → F) →ₗ[F] M) (S : G → Submodule F (K → F))
    (C₀ : ∀ g,Matrix I (J g) F) (hC : ∀ g,Function.Injective (C₀ g).mulVec)
    (hsize : ∀ g,finrank F (S g) + Fintype.card (J g) ≤ Fintype.card K)
    {D₀ : MvPolynomial (K×I) F} (hD₀ : D₀≠0) :
    ∃ Y : (I → F) →ₗ[F] M, A.comp Y = A.comp Y₀ ∧
      (∀ x,Y x-Y₀ x ∈ U) ∧
      eval (fun v => LinearMap.toMatrix' (B.comp Y) v.1 v.2) D₀ ≠ 0 ∧
      ∀ g,finrank F (S g ⊔ (B.comp (Y.comp (C₀ g).mulVecLin)).range : Submodule F (K → F)) =
        finrank F (S g) + Fintype.card (J g) := by
  classical
  let Q (g : G) := Fin (finrank F ((K → F) ⧸ S g))
  let e (g : G) : ((K → F) ⧸ S g) ≃ₗ[F] (Q g → F) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let π g := (e g).toLinearMap.comp (S g).mkQ
  have hp (g : G) : Function.Surjective (π g) := (e g).surjective.comp (S g).mkQ_surjective
  have hsize' (g : G) : Fintype.card (J g) ≤ Fintype.card (Q g) := by
    have hd := (S g).finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hd
    have hh := hsize g
    dsimp [Q]
    rw [Fintype.card_fin]
    omega
  obtain ⟨Y,hY,hU,hD,hQ⟩ :=
    reverse_owner_step U A B hA hB Y₀ π hp C₀ hC hsize' hD₀
  refine ⟨Y,hY,hU,hD,fun g => ?_⟩
  let f := B.comp (Y.comp (C₀ g).mulVecLin)
  have hi : Function.Injective ((S g).mkQ.comp f) := by
    intro x y hh
    exact hQ g (congrArg (e g) hh)
  rw [add_slot_rank (S g) f hi,Module.finrank_fintype_fun_eq_card]

#print axioms reverse_owner_slot_rank_step
end
end RectangularH3.SmallWide.SplitReverse153
