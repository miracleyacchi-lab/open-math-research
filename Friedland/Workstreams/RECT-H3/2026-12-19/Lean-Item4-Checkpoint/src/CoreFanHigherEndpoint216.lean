import CoreFanHigherBase216
import CoreFanHigherOneMarked214
import CoreFanHigherPath210
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! For the one-extra-mark HIGHER path, choose the endpoint blocks
simultaneously subject to an arbitrary nonzero guard on the normalized
block coordinates. The resulting quotient has a basis of literal
products on the actual retained and appended row coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Module Polynomial LinearMap
open scoped BigOperators

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
variable {D : Type} [AddCommGroup D] [Module K D]

abbrev HigherV216 (K : Type) (d : ℕ) := Fin (d+1) → K

noncomputable def higherEndpointOrigin216 {m d : ℕ}
    (F : HigherV216 K d →ₗ[K] ((Fin m → HigherV216 K d) × D))
    (E : Fin m → HigherV216 K d ≃ₗ[K] HigherV216 K d) (i : Fin m) :
    Matrix (Fin (d+1)) (Fin (d+1)) K :=
  LinearMap.toMatrix' ((E i).symm.toLinearMap.comp (higherBlock211 F i))

noncomputable def higherEndpointChanges216 {m d : ℕ}
    (origin : Fin m → Matrix (Fin (d+1)) (Fin (d+1)) K)
    (pt : HigherEndpointIndex210 (Fin m) d → K) (n : ℕ) : Module.End K (HigherV216 K d) :=
  if hn : n<m then (Matrix.of (fun a b => pt (⟨n,hn⟩,a,b)) - origin ⟨n,hn⟩).toLin' else 0

def higherDonor216 (m n : ℕ) : Option (Fin m) :=
  if hn : n<m then some ⟨n,hn⟩ else none

theorem higherEndpoints_products216 {m d : ℕ}
    (F : HigherV216 K d →ₗ[K] ((Fin m → HigherV216 K d) × D))
    (onto : Function.Surjective (higherProjection211 F))
    (inj : ∀ i, Function.Injective ((higherBlock211 F i).comp (higherProjection211 F).ker.subtype))
    (guard : MvPolynomial (HigherEndpointIndex210 (Fin m) d) K) (hg : guard ≠ 0) :
    ∃ (E : Fin m → HigherV216 K d ≃ₗ[K] HigherV216 K d)
      (pt : HigherEndpointIndex210 (Fin m) d → K),
    MvPolynomial.eval pt guard ≠ 0 ∧
    let A := higherEndpointChanges216 (higherEndpointOrigin216 F E) pt
    let base := higherFirstBase216 F E
    let rows := higherOneMarkedRows214 base none (higherDonor216 m) A m
    HigherAllProducts213 rows ∧
      ∀ v, rows (Pi.single (higherLastRow214 (none : Option (Fin m)) m) v) =
        F v+∑ j ∈ Finset.range m, base (Pi.single (higherDonor216 m j) (A j v)) := by
  classical
  obtain ⟨E,hBase⟩ := higherFirstBase_products216 F onto inj
  let origin := higherEndpointOrigin216 F E
  obtain ⟨pt,hpt,hB⟩ := higherAffineChanges_common210 origin guard hg
  let A := higherEndpointChanges216 origin pt
  let base := higherFirstBase216 F E
  refine ⟨E,pt,hpt,?_,?_⟩
  · apply higherOneMarked_closed214 base none (higherDonor216 m) A m hBase
    intro j hj
    have hC : (A j).charpoly =
        (Matrix.of (fun a b => pt (⟨j,hj⟩,a,b)) - origin ⟨j,hj⟩).charpoly := by
      dsimp only [A,higherEndpointChanges216]
      rw [dif_pos hj, Matrix.charpoly_toLin']
    rw [hC]
    exact ⟨IsAlgClosed.splits _, hB ⟨j,hj⟩⟩
  · intro v
    rw [higherOneMarked_last214, higherFirstBase_extra216]

#print axioms higherEndpoints_products216
end RectangularH3.FortyEight.SmallWide
