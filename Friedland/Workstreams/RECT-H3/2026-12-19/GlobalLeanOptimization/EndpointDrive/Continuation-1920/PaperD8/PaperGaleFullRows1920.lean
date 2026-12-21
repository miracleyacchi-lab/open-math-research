import GaleOwners
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.Gale
open Nodal Matrix

/-- Theorem 6.18 consumer: the given relation space is the actual row span
of Γ. The third-factor coordinates are the components of a basis of ker Γ. -/
theorem complexSpan_of_full_gale1920 {a b c r h : ℕ} (hdim : h + c = r)
    (Γ : Matrix (Fin h) (Fin r) ℂ)
    (hΓ : Function.Surjective Γ.mulVec)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (hXY : GaleDirect id Γ x y) : ComplexSpan a b c r := by
  classical
  let A := Γ.mulVecLin
  have hrange : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr hΓ
  have hdimK : Module.finrank ℂ (LinearMap.ker A) = c := by
    have hr := A.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hr
    omega
  let kB := Module.finBasisOfFinrankEq ℂ (LinearMap.ker A) hdimK
  let z (p : Fin r) (k : Fin c) : ℂ := (kB k).val p
  apply Nodal.span_of_dual x y z
  intro F hF
  let G (p : Fin r) := mix (z p) F
  let K (j : Fin b) (i : Fin a) := kB.equivFun.symm (fun k => F k j i)
  have hk (j : Fin b) (i : Fin a) : (K j i).val = fun p => G p j i := by
    funext p
    change (kB.equivFun.symm (fun k => F k j i)).val p = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, G, mix, z, mul_comm]
  have hG (t : Fin h) (j : Fin b) (i : Fin a) :
      ∑ p, Γ t p * G p j i = 0 := by
    have hzero := (K j i).property
    change Γ.mulVec (K j i).val = 0 at hzero
    rw [hk] at hzero
    exact congrFun hzero t
  have hz := hXY G hF hG
  have hker (j : Fin b) (i : Fin a) : K j i = 0 := by
    apply Subtype.ext
    rw [hk]
    funext p
    exact congrFun (congrFun (hz p) j) i
  funext k j i
  have heq := kB.equivFun.symm.injective ((hker j i).trans (map_zero kB.equivFun.symm).symm)
  exact congrFun heq k

theorem grid_of_full_gale1920 {a b c r h : ℕ} (hdim : h + c = r)
    (Γ : Matrix (Fin h) (Fin r) ℂ)
    (hΓ : Function.Surjective Γ.mulVec)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (hXY : GaleDirect id Γ x y) : GridSpan a b c r :=
  grid_of_complex (complexSpan_of_full_gale1920 hdim Γ hΓ x y hXY)

#print axioms complexSpan_of_full_gale1920
#print axioms grid_of_full_gale1920
end RectangularH3.Gale
