import SixOneActualThirdCoords
import SixOneActualRemovedHthird
import SixOneActualExactHR
import SixOneD1ClusterMinor
import Mathlib.Tactic.Ring
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators Matrix
noncomputable section
variable {A B C D : Type*} {L K : A → Type*} {J : D → Type*}

def actualLimitBC
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool) :
    Matrix (ownerIndex A C K) (Sigma J) ℂ :=
  Matrix.of fun r j => (Q r.1 (y (nb j.1 j.2)) r.2.1 * z (owner j.1) r.2.2) *
    (if same j then (vel (nb j.1 j.2) r.1 - vel (owner j.1) r.1) /
      (shift (nb j.1 j.2) - shift (owner j.1)) else 0)

def limitMiddle [∀ d,Fintype (J d)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (d : D) (g : A) (k : K g) : ℂ :=
  ∑ j, Q g (y (nb d j)) k *
    (if same ⟨d,j⟩ then (vel (nb d j) g - vel (owner d) g) /
      (shift (nb d j) - shift (owner d)) else 0) * w d j

theorem actualLimitBC_col_mul [Fintype D] [DecidableEq D] [∀ d,Fintype (J d)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (d : D) (r : ownerIndex A C K) :
    ((actualLimitBC Q y z owner nb shift vel same) * literalKernelWeights w) r d =
      limitMiddle Q y owner nb shift vel same w d r.1 r.2.1 * z (owner d) r.2.2 := by
  rcases r with ⟨g,k,c⟩
  change (∑ j : Sigma J, (Q g (y (nb j.1 j.2)) k * z (owner j.1) c) *
    (if same j then (vel (nb j.1 j.2) g - vel (owner j.1) g) /
      (shift (nb j.1 j.2) - shift (owner j.1)) else 0) *
    (if h : j.1 = d then w d (cast (congrArg J h) j.2) else 0)) = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single d]
  · simp only [dif_pos,cast_eq,limitMiddle]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro d' _ hd
    simp [hd]
  · simp

theorem actualLimitBC_third_row [Fintype D] [DecidableEq D] [∀ d,Fintype (J d)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (d : D) (g : A) (k : K g) :
    actualThirdQ R z (((actualLimitBC Q y z owner nb shift vel same) * literalKernelWeights w).col d)
        ⟨g,k⟩ =
      limitMiddle Q y owner nb shift vel same w d g k •
      (SixOneThirdRemoved.removed (fun r : Sigma K => R r.1) z ⟨g,k⟩).mkQ (z (owner d)) := by
  let P := (SixOneThirdRemoved.removed (fun r : Sigma K => R r.1) z ⟨g,k⟩).mkQ
  change P (fun c => ((actualLimitBC Q y z owner nb shift vel same) *
    literalKernelWeights w) ⟨g,(k,c)⟩ d) = _
  have he : (fun c => ((actualLimitBC Q y z owner nb shift vel same) *
      literalKernelWeights w) ⟨g,(k,c)⟩ d) =
      limitMiddle Q y owner nb shift vel same w d g k • z (owner d) := by
    funext c
    exact actualLimitBC_col_mul Q y z owner nb shift vel same w d ⟨g,(k,c)⟩
  rw [he,map_smul]

theorem limitMiddle_off_receiver [∀ d,Fintype (J d)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (d : D) (g : A) (k : K g)
    (hoff : ∀ j, same ⟨d,j⟩ = true → vel (nb d j) g = vel (owner d) g) :
    limitMiddle Q y owner nb shift vel same w d g k = 0 := by
  unfold limitMiddle
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : same ⟨d,j⟩ = true
  · simp [h,hoff j h]
  · simp [h]

theorem actualLimitOrdinaryA_third_row [DecidableEq A] [DecidableEq B]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (l : Sigma L) (g g' : A) (k : K g) :
    actualThirdQ R z ((actualSixOneO Q y z).col (Sum.inl (l,g'))) ⟨g,k⟩ =
      if g=g' then Q g (y l) k •
        (SixOneThirdRemoved.removed (fun r : Sigma K => R r.1) z ⟨g,k⟩).mkQ (z l) else 0 := by
  let P := (SixOneThirdRemoved.removed (fun r : Sigma K => R r.1) z ⟨g,k⟩).mkQ
  change P (fun c => if g=g' then Q g (y l) k * z l c else 0) = _
  by_cases h : g=g'
  · simp only [h,if_true]
    exact map_smul P _ _
  · simp only [h,if_false]
    exact map_zero P

theorem actualLimitOrdinaryB_third_zero [DecidableEq A] [DecidableEq B]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (hR : ∀ l : Sigma L, l ∈ R l.1)
    (l : Sigma L) (b : B) :
    actualThirdQ R z ((actualSixOneO Q y z).col (Sum.inr (l,b))) = 0 := by
  funext ⟨g,k⟩
  let P := (SixOneThirdRemoved.removed (fun r : Sigma K => R r.1) z ⟨g,k⟩).mkQ
  change P (fun c => ownRadialBase l g * Q g (fun b' => if b'=b then 1 else 0) k * z l c) = 0
  by_cases h : g=l.1
  · subst g
    have hz : P (z l) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact Submodule.subset_span ⟨l,hR l,rfl⟩
    simp only [ownRadialBase,if_true,one_mul]
    change P (Q l.1 (fun b' => if b'=b then 1 else 0) k • z l) = 0
    rw [map_smul,hz,smul_zero]
  · simp only [ownRadialBase,h,if_false,zero_mul]
    exact map_zero P

end
end RectangularH3.FirstAxes.SixOne
