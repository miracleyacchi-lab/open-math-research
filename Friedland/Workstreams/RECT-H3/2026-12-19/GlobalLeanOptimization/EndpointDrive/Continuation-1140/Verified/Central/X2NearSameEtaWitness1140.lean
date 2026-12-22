import X2EtaPhysicalInjective1057
import X2NativeLiteralConormal1057

namespace RectangularH3.X2
open scoped Matrix

/-- The same canonical near receiver has zero conormal at one
nonzero eta chosen by the literal physical matrix, in the positive-
remainder/positive-terminal zero-defect budget. -/
theorem near_same_eta_witness1140
    {K : Type*} [Field K] [Infinite K] {k v w m rEnd d : ℕ}
    (hw : w<v) (hw0 : 0<w)
    (α : Fin (k+1) → K) (hα : Function.Injective α) (hαn : ∀ i, α i≠0)
    (a : K) (ha : ∀ i, a ≠ α i) (han : a≠0)
    (color : Fin v → Bool) (owner : Bool → Fin (k+1))
    (ho : Function.Injective owner)
    (hc : ∀ j, ¬(color j = color (segmentRotation0245 hw j) ∧
      color (segmentRotation0245 hw j) =
        color (segmentRotation0245 hw (segmentRotation0245 hw j))))
    (root : Fin 3 → K) (hr : Function.Injective root) (hroot : ∀ j, root j^3=1)
    (hb : ((m*(k*v+w))/v+rEnd+1+(m+1))*(k*v+w) ≤
          ((k*v+w)+v)*((m*(k*v+w))/v+rEnd+1))
    (offset : Fin (m+1) → ℕ) (linked : ℕ → Bool) :
    let len := fun j : Fin (m+1) => nearEq72Length0945 k v w m rEnd j.val
    (∀ j, 0 < len j) → (∀ j, offset j + len j ≤ d) → offset 0=0 →
    (∀ j : Fin m, offset j.succ = offset j.castSucc+len j.castSucc) →
    offset (Fin.last m)+len (Fin.last m)=d →
    (∀ j i, i < len j → linked (offset j+i) = decide (j≠0 ∧ i=0)) →
    let π := segmentRotation0245 hw
    let lam : NearLabels1057 (k+1) v w → K := nearNativeLambda1057 α a
    let τ : NearLabels1057 (k+1) v w → K := nearNativeTau1057 π color owner root
    ∃ η : K, η ≠ 0 ∧
      let e := nearEtaSameFrame1034 (w:=w) π color owner ho hc root η
      let z := nearThirdTable1057 hw.le e
      Function.Injective (nearZeroOwnerReceiver0945 (d:=d) linked (x2LiteralNumber1034 d linked)
        (x2LiteralLink1034 d linked) (x2LiteralFinal1034 d linked) τ lam z).transpose.mulVec := by
  intro len hlen hbound hfirst hnext hlast hwhere π lam τ
  obtain ⟨η,hη,hInj⟩ := near_eta_physical_injective1057 hw hw0 α hα hαn a ha han color owner root hb
  refine ⟨η,hη,?_⟩
  let e := nearEtaSameFrame1034 (w:=w) π color owner ho hc root η
  let z := nearThirdTable1057 hw.le e
  let M := nearZeroOwnerReceiver0945 (d:=d) linked (x2LiteralNumber1034 d linked)
    (x2LiteralLink1034 d linked) (x2LiteralFinal1034 d linked) τ lam z
  change Function.Injective M.transpose.mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro u hU
  exact near_native_literal_conormal1057 hw color owner ho hc root hr hroot η hη α hαn a han
    len offset hlen hbound hfirst hnext hlast linked hwhere u hInj hU

#print axioms near_same_eta_witness1140
end RectangularH3.X2
