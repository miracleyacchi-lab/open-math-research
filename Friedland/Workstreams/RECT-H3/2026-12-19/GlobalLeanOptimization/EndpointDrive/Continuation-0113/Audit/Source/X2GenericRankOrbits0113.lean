import ContactOpen
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Nat.Find

namespace RectangularH3.X2

open MvPolynomial
open RectangularH3.Contact

variable {R I J : Type*} [Field R] [Fintype I] [Fintype J]

/-- At one concrete rank witness, choose constant row coordinates on the
image and extend over a complement. No choice of a raw-parameter-dependent
projection is used to certify openness. -/
theorem compress_at_witness_0113 (M : Matrix I J R) :
    ∃ P : Matrix (Fin M.rank) I R, Function.Surjective (P*M).mulVec := by
  classical
  let W := LinearMap.range M.mulVecLin
  obtain ⟨Z,hZ⟩ := exists_isCompl W
  let E : W ≃ₗ[R] (Fin M.rank → R) := (Module.finBasis R W).equivFun
  let L := E.toLinearMap.comp (W.projectionOnto Z hZ)
  refine ⟨L.toMatrix',?_⟩
  intro y
  obtain ⟨v,hv⟩ := (E.symm y).property
  refine ⟨v,?_⟩
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  change E (W.projectionOnto Z hZ (M.mulVecLin v)) = y
  rw [hv,Submodule.projectionOnto_apply_left hZ (E.symm y),LinearEquiv.apply_symm_apply]

/-- The dimension bound that is witnessed at one parameter gives a
nonzero polynomial certificate for that bound on the same raw enum. -/
theorem generic_rank_at_least_witness_0113 {σ : Type*}
    (M : Matrix I J (MvPolynomial σ R)) (x₀ : σ → R) :
    Generic (fun x => (M.map (eval x₀)).rank ≤ (M.map (eval x)).rank) := by
  classical
  obtain ⟨P,hP⟩ := compress_at_witness_0113 (M.map (eval x₀))
  let B := (P.map (C : R →+* MvPolynomial σ R))*M
  have e (x : σ → R) : B.map (eval x)=P*(M.map (eval x)) := by
    unfold B
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp [Matrix.map_apply]
  have hG := generic_surjective B ⟨x₀,by simpa only [e] using hP⟩
  apply hG.mono
  intro x hs
  rw [e] at hs
  have hr : LinearMap.range (P*(M.map (eval x))).mulVecLin=⊤ :=
    LinearMap.range_eq_top.mpr hs
  have hh : (P*(M.map (eval x))).rank=(M.map (eval x₀)).rank := by
    rw [Matrix.rank,hr,finrank_top,Module.finrank_pi,Fintype.card_fin]
  exact hh.ge.trans (Matrix.rank_mul_le_right _ _)

theorem rank_attains_max_0113 {σ : Type*} (M : Matrix I J (MvPolynomial σ R)) :
    ∃ x₀ : σ → R, ∀ x : σ → R, (M.map (eval x)).rank ≤ (M.map (eval x₀)).rank := by
  classical
  let P (n : ℕ) := ∃ x : σ → R, (M.map (eval x)).rank=n
  let r := Nat.findGreatest P (Fintype.card I)
  let x0 : σ → R := fun _ => 0
  have hr : P r := Nat.findGreatest_spec (P:=P) (M.map (eval x0)).rank_le_card_height ⟨x0,rfl⟩
  obtain ⟨y,hy⟩ := hr
  refine ⟨y,fun x => ?_⟩
  rw [hy]
  exact Nat.le_findGreatest (P:=P) (M.map (eval x)).rank_le_card_height ⟨x,rfl⟩

/-- If a genuine action transports the rank witnesses of two subsets of
the same count type, all their maxima can be imposed at one common raw
point. The action law is an explicit input, not inferred from the sizes. -/
theorem generic_rank_by_count_0113 {σ T Cnt : Type*} [Fintype T]
    {I' J' : T → Type*} [∀ t,Fintype (I' t)] [∀ t,Fintype (J' t)]
    (cnt : T → Cnt) (M : ∀ t, Matrix (I' t) (J' t) (MvPolynomial σ R))
    (Guard : (σ → R) → Prop) (hGuard : Generic Guard)
    (hCov : ∀ i j, cnt i=cnt j → ∀ x : σ → R, ∃ y : σ → R,
      ((M i).map (eval x)).rank=((M j).map (eval y)).rank) :
    ∃ r : T → ℕ, (∀ i j, cnt i=cnt j → r i=r j) ∧
      Generic (fun x => Guard x ∧ ∀ i, ((M i).map (eval x)).rank=r i) := by
  classical
  choose x₀ hmax using fun i => rank_attains_max_0113 (M i)
  let r (i : T) := ((M i).map (eval (x₀ i))).rank
  have hle (i j : T) (hij : cnt i=cnt j) : r i≤r j := by
    obtain ⟨y,hy⟩ := hCov i j hij (x₀ i)
    exact hy.le.trans (hmax j y)
  have hG (t : T) : Generic (fun x => ((M t).map (eval x)).rank=r t) :=
    (generic_rank_at_least_witness_0113 (M t) (x₀ t)).mono fun x h =>
      le_antisymm (hmax t x) h
  exact ⟨r,fun i j h => le_antisymm (hle i j h) (hle j i h.symm), hGuard.and (generic_forall hG)⟩

#print axioms compress_at_witness_0113
#print axioms generic_rank_by_count_0113
end RectangularH3.X2
