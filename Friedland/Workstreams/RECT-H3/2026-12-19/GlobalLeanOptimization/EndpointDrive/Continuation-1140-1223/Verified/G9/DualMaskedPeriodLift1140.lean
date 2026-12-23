import MaskedPeriodLift1140
namespace RectangularH3.MaskedPeriod1140
open Matrix MvPolynomial
open scoped BigOperators
theorem complex_dual_mask_of_mod1140 {a b d r p : Nat} [Nontrivial (ZMod p)]
    (S T : Finset (Fin r)) (x : Fin r → Fin a → ZMod p)
    (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin d → ZMod p)
    (hs : Function.Surjective (tangentMatrix x (liftMask T y) (liftMask S z)).mulVec) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ,
      ∃ Z : Fin r → Fin d → ℂ,
        Function.Surjective (tangentMatrix X (liftMask T Y) (liftMask S Z)).mulVec := by
  let x₀ : Fin r → Fin a → ℤ := fun t i => ZMod.cast (x t i)
  let y₀ : Fin r → Fin b → ℤ := fun t i => ZMod.cast (y t i)
  let z₀ : Fin r → Fin d → ℤ := fun t i => ZMod.cast (z t i)
  have hm : (tangentMatrix x₀ (liftMask T y₀) (liftMask S z₀)).map (Int.castRingHom (ZMod p)) =
      tangentMatrix x (liftMask T y) (liftMask S z) := by
    have hx : (fun t i => Int.castRingHom (ZMod p) (x₀ t i)) = x := by
      funext t i
      exact ZMod.intCast_zmod_cast (x t i)
    have hy : (fun t i => Int.castRingHom (ZMod p) (liftMask T y₀ t i)) = liftMask T y := by
      funext t i
      unfold liftMask
      split
      · exact ZMod.intCast_zmod_cast (y t i)
      · simp
    have hz : (fun t i => Int.castRingHom (ZMod p) (liftMask S z₀ t i)) = liftMask S z := by
      funext t i
      unfold liftMask
      split
      · exact ZMod.intCast_zmod_cast (z t i)
      · simp
    rw [tangentMatrix_map,hx,hy,hz]
  have hc : Function.Surjective ((tangentMatrix x₀ (liftMask T y₀) (liftMask S z₀)).map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod _ (hm ▸ hs)
  rw [tangentMatrix_map] at hc
  refine ⟨fun t i=>Int.castRingHom ℂ (x₀ t i),fun t i=>Int.castRingHom ℂ (y₀ t i),
    fun t i=>Int.castRingHom ℂ (z₀ t i),?_⟩
  have hz : (fun t i => Int.castRingHom ℂ (liftMask S z₀ t i)) =
      liftMask S (fun t i => Int.castRingHom ℂ (z₀ t i)) := by
    funext t i
    unfold liftMask
    split <;> simp
  have hy' : (fun t i => Int.castRingHom ℂ (liftMask T y₀ t i)) =
      liftMask T (fun t i => Int.castRingHom ℂ (y₀ t i)) := by
    funext t i
    unfold liftMask
    split <;> simp
  rwa [hy',hz] at hc

noncomputable def dualMaskedPoly {a b c d f r : Nat} (S T : Finset (Fin r)) (e : Fin d ↪ Fin c) (g : Fin f ↪ Fin b) :
    Matrix (TensorIndex a f d) (ArmIndex a f d r) (MvPolynomial (Vars a b c r) ℂ) :=
  tangentMatrix (fun t i=>X (t,.inl i)) (liftMask T (fun t j=>X (t,.inr (.inl (g j)))))
    (liftMask S (fun t k=>X (t,.inr (.inr (e k)))))

theorem dual_masked_poly_eval1140 {a b c d f r : Nat} (S T : Finset (Fin r)) (e : Fin d ↪ Fin c) (g : Fin f ↪ Fin b)
    (u : Vars a b c r → ℂ) : (dualMaskedPoly S T e g).map (eval u) =
      tangentMatrix (rawX u) (liftMask T (fun t j=>rawY u t (g j))) (liftMask S (fun t k=>rawZ u t (e k))) := by
  unfold dualMaskedPoly
  rw [tangentMatrix_map]
  have hz : (fun t k => eval u (liftMask S (fun t k=>X (t,.inr (.inr (e k)))) t k)) =
      (liftMask S (fun t k=>rawZ u t (e k))) := by
    funext t k
    unfold liftMask rawZ
    split <;> simp
  have hy : (fun t j => eval u (liftMask T (fun t j=>X (t,.inr (.inl (g j)))) t j)) =
      liftMask T (fun t j=>rawY u t (g j)) := by
    funext t j
    unfold liftMask rawY
    split <;> simp
  rw [hz,hy]
  simp only [eval_X]
  rfl

theorem generic_dual_masked1140 {a b c d f r : Nat} (S T : Finset (Fin r)) (e : Fin d ↪ Fin c) (g : Fin f ↪ Fin b)
    (hw : ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin f → ℂ,
      ∃ Z : Fin r → Fin d → ℂ, Function.Surjective (tangentMatrix X (liftMask T Y) (liftMask S Z)).mulVec) :
    Contact.Generic (fun u : Vars a b c r → ℂ =>
      Function.Surjective (tangentMatrix (rawX u) (liftMask T (fun t j=>rawY u t (g j))) (liftMask S (fun t k=>rawZ u t (e k)))).mulVec) := by
  classical
  have h0 : ∃ u : Vars a b c r → ℂ, Function.Surjective ((dualMaskedPoly S T e g).map (eval u)).mulVec := by
    obtain ⟨x,y,z,hz⟩ := hw
    let u : Vars a b c r → ℂ := fun (t,s) => match s with
      | .inl i => x t i
      | .inr (.inl j) => Function.extend g (y t) 0 j
      | .inr (.inr k) => Function.extend e (z t) 0 k
    have hx : rawX u=x := rfl
    have hy : (fun t j=>rawY u t (g j))=y := by
      funext t j
      change Function.extend g (y t) 0 (g j)=y t j
      exact g.injective.extend_apply _ _ _
    have hz' : (fun t k=>rawZ u t (e k))=z := by
      funext t k
      change Function.extend e (z t) 0 (e k)=z t k
      exact e.injective.extend_apply _ _ _
    refine ⟨u,?_⟩
    rw [dual_masked_poly_eval1140,hx,hy,hz']
    exact hz
  apply (Contact.generic_surjective (dualMaskedPoly S T e g) h0).mono
  intro u h
  rwa [dual_masked_poly_eval1140] at h

#print axioms complex_dual_mask_of_mod1140
#print axioms dual_masked_poly_eval1140
#print axioms generic_dual_masked1140
end RectangularH3.MaskedPeriod1140
