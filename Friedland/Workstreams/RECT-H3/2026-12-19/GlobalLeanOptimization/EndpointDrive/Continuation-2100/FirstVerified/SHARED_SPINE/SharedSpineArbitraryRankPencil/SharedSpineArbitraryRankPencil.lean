import SharedSpineRankPencil
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.SharedSpine
open Matrix Module LinearMap

/-- The arbitrary rank pencil used in LIFTS: if no member of the actual
pencil exceeds the rank of T, G sends the actual kernel of T into its
actual range. The selected (rank+1)-minor is constructed from T itself. -/
theorem linear_rank_pencil_maps_ker {C P : Type*}
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (T G : C →ₗ[ℂ] P)
    (hrank : ∀ t : ℂ, finrank ℂ (LinearMap.range (T+t • G)) ≤ finrank ℂ (LinearMap.range T))
    {e : C} (he : e ∈ LinearMap.ker T) : G e ∈ LinearMap.range T := by
  classical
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
  have hdet (t : ℂ) : (A+t • B).det = 0 := by
    by_contra! hdet
    let N := T+t • G
    have hmat : LinearMap.toMatrix' (post.comp (N.comp lift)) = A+t • B := by
      ext i k
      have hLift : lift (Pi.single k 1)=pre k := by
        simpa only [Pi.basisFun_apply] using (Pi.basisFun ℂ I).constr_basis ℂ pre k
      simp only [LinearMap.toMatrix'_apply, LinearMap.comp_apply, hLift, N,
        LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, A, B,
        Pi.add_apply, Pi.smul_apply]
      rfl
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
  have hdet0 := zero_column_rank_pencil A B j hzero hdet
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

#print axioms linear_rank_pencil_maps_ker
end RectangularH3.SharedSpine
