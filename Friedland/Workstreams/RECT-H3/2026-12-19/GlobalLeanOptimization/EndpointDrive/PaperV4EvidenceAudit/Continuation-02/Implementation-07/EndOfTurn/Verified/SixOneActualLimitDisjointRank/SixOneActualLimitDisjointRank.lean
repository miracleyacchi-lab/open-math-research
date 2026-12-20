import SixOneActualLimitPhysical
import SixOneActualDisjointLabels
import SixOneLiteralReceiverBlock
import SixOneActualThirdCoords
import Mathlib.Logic.Equiv.Set
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators
noncomputable section
variable {A B C D : Type*} {L K T : A → Type*} {J : D → Type*}

abbrev ResThird (R : A → Set (Sigma L)) (z : Sigma L → C → ℂ) (g : A) :=
  (C → ℂ) ⧸ SixOneThirdRemoved.removed R z g

def literalLimitFrame (R : A → Set (Sigma L)) (z : Sigma L → C → ℂ)
    (frame : (g : A) → ResThird R z g ≃ₗ[ℂ] (T g → ℂ)) :
    ((g : Sigma K) → (C → ℂ) ⧸ SixOneThirdRemoved.removed
      (fun r : Sigma K => R r.1) z g) ≃ₗ[ℂ] (Sigma (fun g => K g × T g) → ℂ) where
  toFun u p := frame p.1 (u ⟨p.1,p.2.1⟩) p.2.2
  invFun v g := (frame g.1).symm (fun t => v ⟨g.1,(g.2,t)⟩)
  left_inv := by
    intro u
    funext ⟨g,k⟩
    exact (frame g).symm_apply_apply (u ⟨g,k⟩)
  right_inv := by
    intro u
    funext ⟨g,k,t⟩
    exact congrFun ((frame g).apply_symm_apply (fun t' => u ⟨g,(k,t')⟩)) t
  map_add' := by intro u v; funext p; exact congrFun (map_add (frame p.1) _ _) p.2.2
  map_smul' := by intro a u; funext p; exact congrFun (map_smul (frame p.1) a _) p.2.2

variable [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype C] [Fintype D]
  [DecidableEq D] [∀ g,Fintype (K g)] [∀ d,Fintype (J d)]

def limitPhysicalBank (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) :=
  Matrix.fromCols (actualSixOneO Q y z)
    (actualLimitBC Q y z owner nb shift vel same * literalKernelWeights w)

def limitFrameBank (R : A → Set (Sigma L)) (z : Sigma L → C → ℂ)
    (frame : (g : A) → ResThird R z g ≃ₗ[ℂ] (T g → ℂ))
    {I : Type*} (M : Matrix (ownerIndex A C K) I ℂ) :
    Matrix (Sigma (fun g => K g × T g)) I ℂ :=
  fun p j => literalLimitFrame R z frame (actualThirdQ R z (M.col j)) p

omit [Fintype A] [DecidableEq A] [Fintype C] [∀ g,Fintype (K g)] in
theorem limitFrameBank_mulVec {I : Type*} [Fintype I]
    (R : A → Set (Sigma L)) (z : Sigma L → C → ℂ)
    (frame : (g : A) → ResThird R z g ≃ₗ[ℂ] (T g → ℂ))
    (M : Matrix (ownerIndex A C K) I ℂ) (x : I → ℂ) :
    (limitFrameBank R z frame M).mulVec x =
      literalLimitFrame R z frame (actualThirdQ R z (M.mulVec x)) := by
  let Q := (literalLimitFrame (K:=K) R z frame).toLinearMap.comp (actualThirdQ (K:=K) R z)
  have hcols : ∀ j, Q (M.col j) = (limitFrameBank R z frame M).col j := fun _ => rfl
  calc
    _ = Q ((Matrix.fromCols M M).mulVec (Sum.elim 0 x)) :=
      (SixOneLiteralSubbank.use_projected_physical_subbank Q M M _ hcols x).symm
    _ = _ := by rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero,zero_add]; rfl

def actualReceiverSubbank {O E : A → Type*}
    (R : A → Set (Sigma L)) (z : Sigma L → C → ℂ)
    (frame : (g : A) → ResThird R z g ≃ₗ[ℂ] (T g → ℂ))
    (M : Matrix (ownerIndex A C K) (((Sigma L × A) ⊕ (Sigma L × B)) ⊕ D) ℂ)
    (la : (g : A) → O g ↪ Sigma L) (ld : (g : A) → E g ↪ D)
    (τ : D → A) (hτ : ∀ g j, τ (ld g j) = g) (g : A) :
    Matrix (K g × T g) (O g ⊕ E g) ℂ :=
  fun p j => limitFrameBank R z frame M ⟨g,p⟩ ((literalResidualLabels la ld τ hτ) ⟨g,j⟩)

omit [Fintype C] [∀ g,Fintype (K g)] in
set_option maxHeartbeats 800000 in
theorem actualLimit_disjoint_rank [Fintype B] [∀ g,Fintype (L g)]
    {O E : A → Type*} [∀ g,Fintype (O g)] [∀ g,Fintype (E g)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (frame : (g : A) → ResThird R z g ≃ₗ[ℂ] (T g → ℂ))
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ)
    (la : (g : A) → O g ↪ Sigma L) (ld : (g : A) → E g ↪ D)
    (τ : D → A) (hτ : ∀ g j, τ (ld g j) = g)
    (hoff : ∀ d j g, same ⟨d,j⟩ = true → g ≠ τ d →
      vel (nb d j) g = vel (owner d) g)
    (hLocal : ∀ g, Function.Surjective (actualReceiverSubbank R z frame
      (limitPhysicalBank Q y z owner nb shift vel same w) la ld τ hτ g).mulVec) :
    Function.Surjective (fun u => actualThirdQ R z
      ((limitPhysicalBank Q y z owner nb shift vel same w).mulVec u)) := by
  classical
  let M₀ := limitPhysicalBank Q y z owner nb shift vel same w
  let M := limitFrameBank R z frame M₀
  let e := literalResidualLabels (B:=B) la ld τ hτ
  let ek := (Equiv.sumCongr e.toEquivRange (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))
  have hleft (p : Sigma (fun g => O g ⊕ E g)) : ek (Sum.inl p) = e p := rfl
  have hselected : Function.Surjective (M.submatrix id e).mulVec := by
    apply literalReceiverBlockSurj _ (actualReceiverSubbank R z frame M₀ la ld τ hτ) _ hLocal
    rintro ⟨g,k,t⟩ ⟨g',j⟩
    by_cases h : g'=g
    · subst g'
      simp only [dif_pos,cast_eq]
      rfl
    · rw [dif_neg h]
      rcases j with j|j
      · change frame g (actualThirdQ R z ((actualSixOneO Q y z).col
          (Sum.inl (la g' j,g'))) ⟨g,k⟩) t = 0
        rw [actualLimitOrdinaryA_third_row, if_neg (Ne.symm h)]
        exact congrFun (map_zero (frame g)) t
      · change frame g (actualThirdQ R z (((actualLimitBC Q y z owner nb shift vel same) *
          literalKernelWeights w).col (ld g' j)) ⟨g,k⟩) t = 0
        rw [actualLimitBC_third_row, limitMiddle_off_receiver _ _ _ _ _ _ _ _ _ _ _ (fun j' hj =>
          hoff _ j' _ hj (by rw [hτ]; exact Ne.symm h)), zero_smul]
        exact congrFun (map_zero (frame g)) t
  have hfull : Function.Surjective M.mulVec := by
    apply receiverRank_of_selected_columns M ek
    simpa only [Function.comp_def,hleft] using hselected
  intro u
  obtain ⟨x,hx⟩ := hfull (literalLimitFrame R z frame u)
  rw [limitFrameBank_mulVec] at hx
  exact ⟨x,(literalLimitFrame R z frame).injective hx⟩

end
end RectangularH3.FirstAxes.SixOne
