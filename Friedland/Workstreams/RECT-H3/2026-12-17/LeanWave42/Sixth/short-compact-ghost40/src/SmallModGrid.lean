import ProjectedTangent

/-!
# A small modulus gives a bounded witness directly

When p ≤ 2abc+1, every canonical representative in ZMod p already lies in
the official grid. In this branch, lifting a modular tangent certificate
uses no polynomial interpolation at all.
-/

namespace RectangularH3

theorem grid_of_mod_tangent_of_modulus_le {a b c r p : Nat}
    [NeZero p] [Nontrivial (ZMod p)] (hsize : p ≤ 2 * (a * b * c) + 1)
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    GridSpan a b c r := by
  let rep (n : ZMod p) : Fin (2 * (a * b * c) + 1) := ⟨n.val, (ZMod.val_lt n).trans_le hsize⟩
  have hrep (n : ZMod p) : (Int.castRingHom (ZMod p)) ((rep n).val : ℤ) = n := by
    change (((rep n).val : ℤ) : ZMod p) = n
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val n
  let X := fun t i => rep (x t i)
  let Y := fun t j => rep (y t j)
  let Z := fun t k => rep (z t k)
  let A := tangentMatrix
    (fun t i => ((X t i).val : ℤ))
    (fun t j => ((Y t j).val : ℤ))
    (fun t k => ((Z t k).val : ℤ))
  have hm : A.map (Int.castRingHom (ZMod p)) = tangentMatrix x y z := by
    simp only [A, tangentMatrix_map, X, Y, Z, hrep]
  have hc : Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod A (hm ▸ h)
  let pX := fun t i => ((X t i).val : ℂ)
  let pY := fun t j => ((Y t j).val : ℂ)
  let pZ := fun t k => ((Z t k).val : ℂ)
  have hc' : Function.Surjective (tangentMatrix pX pY pZ).mulVec := by
    dsimp only [A] at hc
    rw [tangentMatrix_map] at hc
    simpa only [Int.coe_castRingHom, Int.cast_natCast, pX, pY, pZ] using hc
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨q,hq⟩ := hc' (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangentMatrix_action pX pY pZ q i j k)

theorem grid_of_mod_projected_tangent_of_modulus_le {a b c r p : Nat}
    [NeZero p] [Nontrivial (ZMod p)] (hsize : p ≤ 2 * (a * b * c) + 1)
    {Q P H : Type*}
    [AddCommGroup Q] [Module (ZMod p) Q] [AddCommGroup P] [Module (ZMod p) P]
    [AddCommGroup H] [Module (ZMod p) H]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (π : (TensorIndex a b c → ZMod p) →ₗ[ZMod p] Q)
    (e : P →ₗ[ZMod p] (TensorIndex a b c → ZMod p))
    (u : H →ₗ[ZMod p] (ArmIndex a b c r → ZMod p)) (D : H →ₗ[ZMod p] P)
    (hp : Function.Surjective (π.comp (tangentMatrix x y z).mulVecLin))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : (tangentMatrix x y z).mulVecLin.comp u = e.comp D)
    (hD : Function.Surjective D) :
    GridSpan a b c r :=
  grid_of_mod_tangent_of_modulus_le hsize x y z
    (surjective_of_projected_lift _ π e u D hp he hu hD)

#print axioms grid_of_mod_tangent_of_modulus_le
#print axioms grid_of_mod_projected_tangent_of_modulus_le

end RectangularH3
