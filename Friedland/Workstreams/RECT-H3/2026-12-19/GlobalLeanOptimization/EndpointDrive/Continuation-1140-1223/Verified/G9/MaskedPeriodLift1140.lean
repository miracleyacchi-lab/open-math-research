import ProjectedTangent
import ContactOpen

namespace RectangularH3.MaskedPeriod1140
open Matrix MvPolynomial
open scoped BigOperators

/-- A supported block test keeps all pair marks; first and second arms of
inactive marks are zero, but their complete third arms remain. -/
def liftMask {r d : Nat} {K : Type*} [Zero K] (S : Finset (Fin r))
    (z : Fin r → Fin d → K) : Fin r → Fin d → K :=
  fun t k => if t ∈ S then z t k else 0

theorem complex_mask_of_mod1140 {a b d r p : Nat} [Nontrivial (ZMod p)]
    (S : Finset (Fin r)) (x : Fin r → Fin a → ZMod p)
    (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin d → ZMod p)
    (hs : Function.Surjective (tangentMatrix x y (liftMask S z)).mulVec) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ,
      ∃ Z : Fin r → Fin d → ℂ,
        Function.Surjective (tangentMatrix X Y (liftMask S Z)).mulVec := by
  let x₀ : Fin r → Fin a → ℤ := fun t i => ZMod.cast (x t i)
  let y₀ : Fin r → Fin b → ℤ := fun t i => ZMod.cast (y t i)
  let z₀ : Fin r → Fin d → ℤ := fun t i => ZMod.cast (z t i)
  have hm : (tangentMatrix x₀ y₀ (liftMask S z₀)).map (Int.castRingHom (ZMod p)) =
      tangentMatrix x y (liftMask S z) := by
    have hx : (fun t i => Int.castRingHom (ZMod p) (x₀ t i)) = x := by
      funext t i
      exact ZMod.intCast_zmod_cast (x t i)
    have hy : (fun t i => Int.castRingHom (ZMod p) (y₀ t i)) = y := by
      funext t i
      exact ZMod.intCast_zmod_cast (y t i)
    have hz : (fun t i => Int.castRingHom (ZMod p) (liftMask S z₀ t i)) = liftMask S z := by
      funext t i
      unfold liftMask
      split
      · exact ZMod.intCast_zmod_cast (z t i)
      · simp
    rw [tangentMatrix_map,hx,hy,hz]
  have hc : Function.Surjective ((tangentMatrix x₀ y₀ (liftMask S z₀)).map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod _ (hm ▸ hs)
  rw [tangentMatrix_map] at hc
  refine ⟨fun t i=>Int.castRingHom ℂ (x₀ t i),fun t i=>Int.castRingHom ℂ (y₀ t i),
    fun t i=>Int.castRingHom ℂ (z₀ t i),?_⟩
  have hz : (fun t i => Int.castRingHom ℂ (liftMask S z₀ t i)) =
      liftMask S (fun t i => Int.castRingHom ℂ (z₀ t i)) := by
    funext t i
    unfold liftMask
    split <;> simp
  rwa [hz] at hc

abbrev Vars (a b c r : Nat) := ArmIndex a b c r

def rawX {a b c r : Nat} (u : Vars a b c r → ℂ) (t : Fin r) (i : Fin a) :=
  u (t,.inl i)
def rawY {a b c r : Nat} (u : Vars a b c r → ℂ) (t : Fin r) (j : Fin b) :=
  u (t,.inr (.inl j))
def rawZ {a b c r : Nat} (u : Vars a b c r → ℂ) (t : Fin r) (k : Fin c) :=
  u (t,.inr (.inr k))

noncomputable def maskedPoly {a b c d r : Nat} (S : Finset (Fin r)) (e : Fin d ↪ Fin c) :
    Matrix (TensorIndex a b d) (ArmIndex a b d r) (MvPolynomial (Vars a b c r) ℂ) :=
  tangentMatrix (fun t i=>X (t,.inl i)) (fun t j=>X (t,.inr (.inl j)))
    (liftMask S (fun t k=>X (t,.inr (.inr (e k)))))

theorem masked_poly_eval1140 {a b c d r : Nat} (S : Finset (Fin r)) (e : Fin d ↪ Fin c)
    (u : Vars a b c r → ℂ) : (maskedPoly S e).map (eval u) =
      tangentMatrix (rawX u) (rawY u) (liftMask S (fun t k=>rawZ u t (e k))) := by
  unfold maskedPoly
  rw [tangentMatrix_map]
  have hz : (fun t k => eval u (liftMask S (fun t k=>X (t,.inr (.inr (e k)))) t k)) =
      (liftMask S (fun t k=>rawZ u t (e k))) := by
    funext t k
    unfold liftMask rawZ
    split <;> simp
  rw [hz]
  simp only [eval_X]
  rfl

theorem generic_masked1140 {a b c d r : Nat} (S : Finset (Fin r)) (e : Fin d ↪ Fin c)
    (hw : ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ,
      ∃ Z : Fin r → Fin d → ℂ, Function.Surjective (tangentMatrix X Y (liftMask S Z)).mulVec) :
    Contact.Generic (fun u : Vars a b c r → ℂ =>
      Function.Surjective (tangentMatrix (rawX u) (rawY u) (liftMask S (fun t k=>rawZ u t (e k)))).mulVec) := by
  classical
  have h0 : ∃ u : Vars a b c r → ℂ, Function.Surjective ((maskedPoly S e).map (eval u)).mulVec := by
    obtain ⟨x,y,z,hz⟩ := hw
    let u : Vars a b c r → ℂ := fun (t,s) => match s with
      | .inl i => x t i
      | .inr (.inl j) => y t j
      | .inr (.inr k) => Function.extend e (z t) 0 k
    have hx : rawX u=x := rfl
    have hy : rawY u=y := rfl
    have hz' : (fun t k=>rawZ u t (e k))=z := by
      funext t k
      change Function.extend e (z t) 0 (e k)=z t k
      exact e.injective.extend_apply _ _ _
    refine ⟨u,?_⟩
    rw [masked_poly_eval1140,hx,hy,hz']
    exact hz
  apply (Contact.generic_surjective (maskedPoly S e) h0).mono
  intro u h
  rwa [masked_poly_eval1140] at h

#print axioms complex_mask_of_mod1140
#print axioms masked_poly_eval1140
#print axioms generic_masked1140
end RectangularH3.MaskedPeriod1140
