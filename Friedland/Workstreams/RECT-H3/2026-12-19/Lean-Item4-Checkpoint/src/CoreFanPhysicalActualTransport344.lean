import CoreFanPhysicalMarkFrame343
import CoreFanExtendedLow309

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

def physicalCurry344 {A B : Type*} : (A × B → ℂ) ≃ₗ[ℂ] (A → B → ℂ) where
  toFun m a b := m (a,b)
  invFun m z := m z.1 z.2
  left_inv := by intro m; funext ⟨a,b⟩; rfl
  right_inv := by intro m; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem physical_extended_readout344 {a b c r : ℕ} {σ W : Type*}
    [AddCommGroup W] [Module ℂ W]
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (i : Fin r)
    (F : (Fin b → ℂ) →ₗ[ℂ] W) (hF : ker F = extendedLow309 e f z i)
    (dx : Fin a → ℂ) (dy : Fin b → ℂ)
    (hC : (fun ma mb =>
        (literalMarkOf294 (z ∘ e)).x i ma * dy mb +
        dx ma * (literalMarkOf294 (z ∘ e)).y i mb) ∈
      (extendedContact308 e f z).map physicalCurry344.toLinearMap) :
    F dy = 0 := by
  rw [Submodule.mem_map_equiv] at hC
  apply LinearMap.mem_ker.mp
  rw [hF]
  let u : PairArm300 a b → ℂ := Sum.elim dx dy
  refine ⟨u, ?_, ?_⟩
  · change ((pairPoly300 i).map (eval (z ∘ e))).mulVecLin u ∈ extendedContact308 e f z
    convert hC using 1
    funext p
    change ((pairPoly300 i).map (eval (z ∘ e)) *ᵥ u) p = _
    rw [pair_tangent_eval300]
    exact add_comm _ _
  · funext j
    exact pair_second_eval301 (z ∘ e) u j

theorem physical_extended_own344 {a b c r : ℕ} {σ W : Type*}
    [AddCommGroup W] [Module ℂ W]
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (i : Fin r)
    (F : (Fin b → ℂ) →ₗ[ℂ] W) (hF : ker F = extendedLow309 e f z i) :
    F ((literalMarkOf294 (z ∘ e)).y i) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [hF]
  exact fan_extended_low_own_radial309 e f z i

/-- Literal Gram contact and low readout in common normalized coordinates.
The contact target is the image of the original extended contact space,
not a freely chosen range. -/
theorem physical_extended_frame344 {a b c r k : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (t : Fin k ↪ Fin r)
    (other : ∀ i : Fin k, Fin (k-1) ≃ {j : Fin k // j ≠ i})
    (d : Fin r → ℕ)
    (F : ∀ i, (Fin b → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))
    (hF : ∀ i, ker (F i) = extendedLow309 e f z i)
    (hOther : ∀ i (g : Fin (k-1) ↪ {j : Fin r // j ≠ i}),
      LinearIndependent ℂ (fun j => F i ((literalMarkOf294 (z ∘ e)).y (g j).val)))
    (hx : LinearIndependent ℂ (fun i => (literalMarkOf294 (z ∘ e)).x (t i)))
    (hy : LinearIndependent ℂ (fun i => (literalMarkOf294 (z ∘ e)).y (t i))) :
    ∃ (U V : Type) (_ : Finite U) (_ : Finite V)
      (_ : DecidableEq U) (_ : DecidableEq V) (p : Fin k ↪ U) (q : Fin k ↪ V)
      (P : (Fin a → ℂ) ≃ₗ[ℂ] (U → ℂ)) (Q : (Fin b → ℂ) ≃ₗ[ℂ] (V → ℂ)),
      let S := (extendedContact308 e f z).map
        (physicalCurry344.trans (physicalMatrixTransport342 P Q)).toLinearMap
      let F' (i : Fin k) := (F (t i)).comp Q.symm.toLinearMap
      (∀ i,
        P ((literalMarkOf294 (z ∘ e)).x (t i)) = Pi.single (p i) 1 ∧
        Q ((literalMarkOf294 (z ∘ e)).y (t i)) = Pi.single (q i) 1) ∧
      (∀ i (v : literalCrossDomain320 (p i) (q i) S), F' i v.val.2 = 0) ∧
      (∀ i, F' i (Pi.single (q i) 1) = 0) ∧
      (∀ i, LinearIndependent ℂ (fun j => F' i (Pi.single (q (other i j).val) 1))) ∧
      ∀ i (v : literalCrossDomain320 (p i) (q i) S),
        literalCrossMap320 (p i) (q i) v.val ∈ physicalCellRecord323 p q := by
  let x i := (literalMarkOf294 (z ∘ e)).x (t i)
  let y i := (literalMarkOf294 (z ∘ e)).y (t i)
  obtain ⟨U,V,hU,hV,dU,dV,p,q,P,Q,hPQ,_⟩ := physicalNormalizedContact342 x y hx hy
  let S := (extendedContact308 e f z).map physicalCurry344.toLinearMap
  have hOther' (i : Fin k) : LinearIndependent ℂ
      (fun j => F (t i) (y (other i j).val)) := by
    let g : Fin (k-1) ↪ {j : Fin r // j ≠ t i} :=
      ⟨fun j => ⟨t (other i j).val, fun h =>
        (other i j).property (t.injective h)⟩,
        fun l m h => (other i).injective (Subtype.ext (t.injective (congrArg Subtype.val h)))⟩
    exact hOther (t i) g
  have h := physicalProjectionTransport342 x y p q P Q (fun i => (hPQ i).1)
    (fun i => (hPQ i).2) S (fun i j => (other i j).val) (fun i => F (t i))
    (fun i dx dy => physical_extended_readout344 e f z (t i) (F (t i)) (hF (t i)) dx dy)
    (fun i => physical_extended_own344 e f z (t i) (F (t i)) (hF (t i))) hOther'
  refine ⟨U,V,hU,hV,dU,dV,p,q,P,Q,?_⟩
  rw [show (physicalCurry344.trans (physicalMatrixTransport342 P Q)).toLinearMap =
      (physicalMatrixTransport342 P Q).toLinearMap.comp physicalCurry344.toLinearMap by rfl,
      Submodule.map_comp]
  exact ⟨hPQ,h.1,h.2.1,h.2.2,fun i v => physical_cross_mem_record323 p q _ i v⟩

#print axioms physical_extended_readout344
#print axioms physical_extended_frame344
end
end RectangularH3.FortyEight.SmallWide
