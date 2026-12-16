import SplitDiagnostic
import SquareHyperplaneFlag

namespace RectangularH3.Contact
open Module
variable {K : Type*} [Field K]

def squareDiagEval (n : ℕ) : (SquareRows n → K) →ₗ[K] K :=
  LinearMap.proj (squareDiagnostic n)

abbrev squareGenuine (K : Type*) [Field K] (n : ℕ) := LinearMap.ker (squareDiagEval (K := K) n)

def squareTruePrivate (n : ℕ) : squareGenuine K n →ₗ[K] (SquareAxis n → K) :=
  (squarePrivateProjection n).comp
    ((squareActualMatrix n).mulVecLin.comp (squareGenuine K n).subtype)

def squareCommonProjection (n : ℕ) :
    (SquareAxis n × Bool → K) →ₗ[K] (SquareAxis n → K) where
  toFun w a := w (a,true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def squareResidualMap (n : ℕ) :
    LinearMap.ker (squareTruePrivate (K := K) n) →ₗ[K] (SquareAxis n → K) :=
  (squareCommonProjection n).comp ((squareActualMatrix n).mulVecLin.comp
    ((squareGenuine K n).subtype.comp (LinearMap.ker (squareTruePrivate n)).subtype))

noncomputable abbrev squareResidualSpace (K : Type*) [Field K] (n : ℕ) :=
  LinearMap.range (squareResidualMap (K := K) n)

theorem squareResidualMap_injective (n : ℕ) :
    Function.Injective (squareResidualMap (K := K) n) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  apply squareActual_injective n
  funext ⟨i,c⟩
  cases c
  · have ha := congrFun (LinearMap.mem_ker.mp a.property) i
    have hb := congrFun (LinearMap.mem_ker.mp b.property) i
    exact ha.trans hb.symm
  · exact congrFun h i

theorem squareResidual_hyperplane (n : ℕ) :
    finrank K (squareResidualSpace K n) + 1 = finrank K (SquareAxis n → K) := by
  classical
  let D := squareDiagEval (K := K) n
  have hDs : Function.Surjective D := by
    intro y
    exact ⟨Pi.single (squareDiagnostic n) y,by simp [D,squareDiagEval]⟩
  have hD := LinearMap.finrank_range_add_finrank_ker
    (K := K) (V := SquareRows n → K) (V₂ := K) D
  rw [LinearMap.range_eq_top.mpr hDs,finrank_top,finrank_self] at hD
  have hP : Function.Surjective (squareTruePrivate (K := K) n) := by
    intro y
    obtain ⟨v,h0,hy⟩ := ((square_true_private_and_diagnostic_excluded (K := K) n).1) y
    exact ⟨⟨v,h0⟩,hy⟩
  have hp := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := squareGenuine K n) (V₂ := SquareAxis n → K) (squareTruePrivate n)
  rw [LinearMap.range_eq_top.mpr hP,finrank_top] at hp
  have hR := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := LinearMap.ker (squareTruePrivate (K := K) n)) (V₂ := SquareAxis n → K) (squareResidualMap n)
  have hzero : finrank K ↥(LinearMap.ker (squareResidualMap (K := K) n)) = 0 := by
    have hk : LinearMap.ker (squareResidualMap (K := K) n) = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      apply squareResidualMap_injective (K := K) n
      exact (LinearMap.mem_ker.mp hx).trans (map_zero _).symm
    exact (congrArg (fun S : Submodule K ↥(LinearMap.ker (squareTruePrivate (K := K) n)) =>
      finrank K ↥S) hk).trans (finrank_bot _ _)
  have hcount : finrank K (SquareRows n → K) = 2 * finrank K (SquareAxis n → K) := by
    simp [SquareRows,SquareAxis,Fintype.card_sum]
    omega
  let p := finrank K ↥(LinearMap.ker (squareTruePrivate (K := K) n))
  let g := finrank K (squareGenuine K n)
  let m := finrank K (SquareAxis n → K)
  change 1 + g = _ at hD
  rw [hcount] at hD
  change m + p = g at hp
  change finrank K (squareResidualSpace K n) +
    finrank K ↥(LinearMap.ker (squareResidualMap (K := K) n)) = p at hR
  change _ + 1 = m
  omega

theorem squareResidual_misses (n : ℕ) :
    (fun a : SquareAxis n => if a = .inl 0 then (1 : K) else 0) ∉ squareResidualSpace K n := by
  rintro ⟨u,hu⟩
  have he := (square_true_private_and_diagnostic_excluded (K := K) n).2 u.val.val u.val.property
  apply he
  rw [squareDiagnostic_entry]
  funext ⟨i,b⟩
  cases b
  · have h0 : (squareActualMatrix (K := K) n).mulVec u.val.val (i,false) = 0 :=
      congrFun (LinearMap.mem_ker.mp u.property) i
    simpa using h0
  · have h1 : (squareActualMatrix (K := K) n).mulVec u.val.val (i,true) =
        (if i = .inl 0 then 1 else 0) := congrFun hu i
    simpa using h1

#print axioms squareResidual_hyperplane
#print axioms squareResidual_misses
end RectangularH3.Contact
