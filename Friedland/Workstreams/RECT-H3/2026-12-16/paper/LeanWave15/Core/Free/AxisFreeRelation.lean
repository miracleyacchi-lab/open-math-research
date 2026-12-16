import GaleBlocks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
An *arbitrary* Gale row system on the actual pair normals suffices.
No prescribed pivot chart, normalization of relation rows or row-rank
hypothesis is needed.  Pick c independent vectors in the relation kernel,
which has dimension at least R−#rows.  These vectors are the coordinates
of the genuine third factors, chosen before the target tensor.
-/
namespace RectangularH3.AxisGraph
open Nodal Gale
noncomputable section
variable {a b c R : ℕ} {J : Type} [Fintype J]

theorem span_of_relation (M : J → Fin R → ℂ) (hc : c + Fintype.card J ≤ R)
    (x : Fin R → Fin a → ℂ) (y : Fin R → Fin b → ℂ)
    (h : GaleDirect id M x y) : ComplexSpan a b c R := by
  let L : Matrix J (Fin R) ℂ := M
  let K := LinearMap.ker L.mulVecLin
  have hdim : c ≤ Module.finrank ℂ K := by
    have hr := L.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
    have hb : Module.finrank ℂ (LinearMap.range L.mulVecLin) ≤ Fintype.card J :=
      L.rank_le_card_height
    unfold K
    omega
  let e := Fin.castLEEmb hdim
  let u := Module.finBasis ℂ K
  let z : Matrix (Fin R) (Fin c) ℂ := fun p k => (u (e k)).val p
  have hL : L*z = 0 := by
    ext j k
    have hz : L.mulVec (u (e k)).val = 0 := (u (e k)).property
    exact congrFun hz j
  apply span_of_dual x y z
  intro F hF
  have hs (j : J) (k : Fin b) (l : Fin a) :
      ∑ p, M j p * mix (z p) F k l = 0 := by
    let f : Fin c → ℂ := fun t => F t k l
    change L.mulVec (z.mulVec f) j = 0
    rw [Matrix.mulVec_mulVec,hL,Matrix.zero_mulVec]
    rfl
  have hz := h _ hF hs
  have hi := (u.linearIndependent.comp e e.injective)
  funext t k l
  have hker : ∑ i, F i k l • u (e i) = 0 := by
    apply Subtype.ext
    change K.subtype (∑ i, F i k l • u (e i)) = 0
    rw [map_sum]
    simp_rw [map_smul]
    funext p
    have hh := congrFun (congrFun (hz p) k) l
    simpa only [mix,z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,Pi.zero_apply,
      Submodule.subtype_apply] using hh
  exact Fintype.linearIndependent_iff.mp hi (fun i => F i k l) hker t

#print axioms span_of_relation
end
end RectangularH3.AxisGraph
