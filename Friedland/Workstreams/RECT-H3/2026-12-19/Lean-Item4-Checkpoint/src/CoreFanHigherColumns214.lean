import CoreFanHigherIterate213

/-! Read the formal iterative construction on the physical row
inclusions. These equations are exactly the predecessor / donor
changes in HIGHER §3, not only an abstract kernel isomorphism. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap

universe u
variable {K I V Q : Type u} [Field K] [DecidableEq I]
  [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

def higherRowAppend214 (f : (I → V) →ₗ[K] Q) (prev donor : I) (A : V →ₗ[K] V) :
    (Option I → V) →ₗ[K] Q :=
  (higherPlainAppend211 f (higherChange208 prev donor A)).comp
    (higherOptionRows213 (K:=K)).symm.toLinearMap

theorem higherRowAppend_old214 (f : (I → V) →ₗ[K] Q) (prev donor : I) (A : V →ₗ[K] V)
    (i : I) (v : V) :
    higherRowAppend214 f prev donor A (Pi.single (.some i) v) = f (Pi.single i v) := by
  have h : (higherOptionRows213 (K:=K)).symm (Pi.single (.some i) v) = (Pi.single i v,0) := by
    apply Prod.ext
    · funext j
      change (Pi.single (.some i) v : Option I → V) (.some j) = (Pi.single i v : I → V) j
      by_cases he : j=i <;> simp [he]
    · change (Pi.single (.some i) v : Option I → V) none = 0
      simp
  change higherPlainAppend211 f (higherChange208 prev donor A)
    ((higherOptionRows213 (K:=K)).symm (Pi.single (.some i) v)) = _
  rw [h,higherPlainAppend_apply211]
  simp

theorem higherRowAppend_new214 (f : (I → V) →ₗ[K] Q) (prev donor : I) (A : V →ₗ[K] V)
    (v : V) :
    higherRowAppend214 f prev donor A (Pi.single none v) =
      f (Pi.single prev v) + f (Pi.single donor (A v)) := by
  have h : (higherOptionRows213 (K:=K)).symm (Pi.single (none : Option I) v) = ((0 : I → V),v) := by
    apply Prod.ext
    · funext j
      change (Pi.single (none : Option I) v : Option I → V) (.some j) = 0
      simp
    · change (Pi.single (none : Option I) v : Option I → V) none = v
      simp
  change higherPlainAppend211 f (higherChange208 prev donor A)
    ((higherOptionRows213 (K:=K)).symm (Pi.single none v)) = _
  rw [h,higherPlainAppend_apply211]
  change f (0 + ((Pi.single prev v : I → V) + (Pi.single donor (A v) : I → V))) = _
  rw [zero_add,map_add]

#print axioms higherRowAppend_old214
#print axioms higherRowAppend_new214
end RectangularH3.FortyEight.SmallWide
