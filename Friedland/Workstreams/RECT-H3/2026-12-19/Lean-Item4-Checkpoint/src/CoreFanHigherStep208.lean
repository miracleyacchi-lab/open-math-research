import CoreFanHigherLiteral207
import CoreFanHigherSpectrum207

/-! Exact local HIGHER step: a nonzero Bézout certificate for the
actual endpoint difference suffices for a basis by genuine products. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Polynomial

variable {K I J : Type*} [Field K] [DecidableEq I]
  {V Q : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

def higherFreeRow208 : V ≃ₗ[K] LinearMap.ker (0 : V →ₗ[K] V) where
  toFun x := ⟨x, by simp⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def higherChange208 (prev donor : I) (A : V →ₗ[K] V) : V →ₗ[K] (I → V) :=
  LinearMap.single K (fun _ => V) prev + (LinearMap.single K (fun _ => V) donor).comp A

theorem higherOneBlockStep208 [FiniteDimensional K V]
    (f : (I → V) →ₗ[K] Q) (old : Basis J K (LinearMap.ker f))
    (prev donor : I) (A : Module.End K V) (u v : Polynomial K)
    (hs : A.charpoly.Splits)
    (hz : u*A.charpoly+v*A.charpoly.derivative=1) :
    ∃ (eigen : Basis (A.charpoly.rootSet K) K V)
      (new : Basis (J ⊕ A.charpoly.rootSet K) K
        (LinearMap.ker (higherAppendMap207 f (higherChange208 prev donor A) (0 : V →ₗ[K] V)))),
      ∀ j, higherPhysicalRows207 (new (.inr j)).val =
        fun i => Option.elim i (1:K)
          (fun t => -((if t=prev then 1 else 0) + if t=donor then (j:K) else 0)) • eigen j := by
  classical
  obtain ⟨eig,hEig⟩ := higherEigenbasisOfBezout207 A u v (by simpa using hs) hz
  let fresh := eig.map (higherFreeRow208 (K:=K))
  refine ⟨eig, higherAppendBasis207 f (higherChange208 prev donor A) 0 old fresh, ?_⟩
  intro j
  apply higherAppendBasis_new207
  intro i
  change (Pi.single prev (eig j) : I → V) i + (Pi.single donor (A (eig j)) : I → V) i =
    ((if i=prev then 1 else 0) + if i=donor then (j:K) else 0) • eig j
  exact higherEigenCorrection207 A prev donor (eig j) j (hEig j) i

#print axioms higherOneBlockStep208
end RectangularH3.FortyEight.SmallWide
