import SharedSpinePolynomialRankColumn
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.SharedSpine
open Matrix Module LinearMap
open scoped Polynomial

/-- First coefficient of an arbitrary degree polynomial path of constant-rank
normals sends the actual kernel of its base form into the base range.
Only coordinate polynomial evaluations of the same curve are used. -/
theorem polynomial_rank_curve_maps_ker {C P : Type*}
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (curve : ℂ → C →ₗ[ℂ] P) (G : C →ₗ[ℂ] P)
    (hpoly : ∀ (u : C) (l : Dual ℂ P), ∃ q : ℂ[X],
      (∀ t : ℂ, q.eval t = l (curve t u)) ∧ q.coeff 1 = l (G u))
    (hrank : ∀ t : ℂ, finrank ℂ (LinearMap.range (curve t)) ≤ finrank ℂ (LinearMap.range (curve 0)))
    {e : C} (he : e ∈ LinearMap.ker (curve 0)) : G e ∈ LinearMap.range (curve 0) := by
  classical
  let T := curve 0
  change e ∈ LinearMap.ker T at he
  change G e ∈ LinearMap.range T
  by_contra! heG
  let U := LinearMap.range T
  obtain ⟨φ,hφ,hφU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem heG inferInstance
  obtain ⟨l,hl⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let p := finrank ℂ U
  let b : Basis (Fin p) ℂ U := Module.finBasis ℂ U
  let I := Fin p ⊕ Unit
  let j : I := Sum.inr ()
  let pre : I → C := Sum.elim (fun i => g (b i)) (fun _ => e)
  let coord : I → (P →ₗ[ℂ] ℂ) :=
    Sum.elim (fun i => (b.coord i).comp l) (fun _ => φ)
  let post : P →ₗ[ℂ] (I → ℂ) := LinearMap.pi coord
  let lift : (I → ℂ) →ₗ[ℂ] C := (Pi.basisFun ℂ I).constr ℂ pre
  let A : Matrix I I ℂ := fun i k => post (T (pre k)) i
  let B : Matrix I I ℂ := fun i k => post (G (pre k)) i
  have hpre (i : Fin p) : T (pre (Sum.inl i)) = (b i : P) := by
    exact congrArg Subtype.val (LinearMap.congr_fun hg (b i))
  have hleft (v : U) : l (v : P) = v := LinearMap.congr_fun hl v
  have hkill (v : U) : φ (v : P) = 0 := by
    have h : φ (v : P) ∈ U.map φ := Submodule.mem_map_of_mem v.property
    change φ (v : P) ∈ (LinearMap.range T).map φ at h
    simpa only [hφU, Submodule.mem_bot] using h
  have hzero (i : I) : A i j = 0 := by
    change post (T e) i = 0
    rw [LinearMap.mem_ker.1 he, map_zero]
    rfl
  choose poly hEval hLinear using hpoly
  let Q : Matrix I I ℂ[X] := fun i k => poly (pre k) (coord i)
  have hQ0 : Q.map (fun q => q.coeff 0) = A := by
    ext i k
    change (poly (pre k) (coord i)).coeff 0 = coord i (T (pre k))
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hEval _ _ 0
  have hQ1 : (fun i => (Q i j).coeff 1) = fun i => B i j := by
    funext i
    exact hLinear _ _
  have hdet (t : ℂ) : (Q.map (Polynomial.evalRingHom t)).det = 0 := by
    by_contra! hdet
    let N := curve t
    have hmat : LinearMap.toMatrix' (post.comp (N.comp lift)) =
        Q.map (Polynomial.evalRingHom t) := by
      ext i k
      have hLift : lift (Pi.single k 1)=pre k := by
        simpa only [Pi.basisFun_apply] using (Pi.basisFun ℂ I).constr_basis ℂ pre k
      rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply, hLift]
      exact (hEval (pre k) (coord i) t).symm
    have hcomp : Function.Injective (post.comp (N.comp lift)) := by
      have H := Matrix.mulVec_injective_of_det_ne_zero hdet
      rw [← hmat] at H
      intro u v huv
      apply H
      rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact huv
    let f := (N.comp lift).rangeRestrict
    have hInj : Function.Injective f := by
      intro u v huv
      apply hcomp
      exact congrArg post (congrArg Subtype.val huv)
    have hdim := LinearMap.finrank_le_finrank_of_injective hInj
    have hsub : LinearMap.range (N.comp lift) ≤ LinearMap.range N := by
      rintro _ ⟨x,rfl⟩
      exact ⟨lift x,rfl⟩
    have hbound := hdim.trans ((Submodule.finrank_mono hsub).trans (hrank t))
    change finrank ℂ (I → ℂ) ≤ p at hbound
    simp [I] at hbound
  have hdet0 := zero_column_polynomial_rank_curve Q j
    (fun i => calc
      _ = (Q.map (fun q => q.coeff 0)) i j := rfl
      _ = A i j := congrFun (congrFun hQ0 i) j
      _ = 0 := hzero i) hdet
  rw [hQ0,hQ1] at hdet0
  let topRight : Matrix (Fin p) Unit ℂ := fun i _ => B (Sum.inl i) j
  let botRight : Matrix Unit Unit ℂ := fun _ _ => φ (G e)
  have heq : A.updateCol j (fun i => B i j) =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) topRight 0 botRight := by
    ext i k
    cases i with
    | inl i =>
      cases k with
      | inl k =>
        have hA : A (Sum.inl i) (Sum.inl k) = (1 : Matrix (Fin p) (Fin p) ℂ) i k := by
          dsimp only [A]
          rw [hpre]
          change b.coord i (l (b k : P)) = _
          rw [hleft]
          simp [Basis.coord_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
        simp [j, hA]
      | inr k => cases k; simp [j,topRight, Matrix.fromBlocks]
    | inr i =>
      cases i
      cases k with
      | inl k =>
        have hA : A (Sum.inr ()) (Sum.inl k) = 0 := by
          dsimp only [A]
          rw [hpre]
          exact hkill (b k)
        simp [j,hA]
      | inr k => cases k; simp [j,botRight,B,post,coord,pre, Matrix.fromBlocks]
  rw [heq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique] at hdet0
  exact hφ hdet0

#print axioms polynomial_rank_curve_maps_ker
end RectangularH3.SharedSpine
