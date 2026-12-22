import X2EtaRestoreLiteral1057

namespace RectangularH3.X2

/-- According to the original §8.43 zero-defect budget, the physical
positive-remainder (72) literal matrix has one injective nonzero eta.
No determinant of a Jordan or independently fitted frame is mixed in. -/
theorem near_eta_physical_injective1057
    {K : Type*} [Field K] [Infinite K] {k v w m rEnd : ℕ} (hw : w<v) (hw0 : 0<w)
    (α : Fin (k+1) → K) (ha : Function.Injective α) (hn : ∀ i, α i ≠ 0)
    (a : K) (hs : ∀ i, a ≠ α i) (ha0 : a ≠ 0)
    (color : Fin v → Bool) (owner : Bool → Fin (k+1)) (root : Fin 3 → K)
    (hb : ((m*(k*v+w))/v+rEnd+1+(m+1))*(k*v+w) ≤
          ((k*v+w)+v)*((m*(k*v+w))/v+rEnd+1)) :
    let ℓ := fun j : Fin (m+1) => nearEq72Length0945 k v w m rEnd j.val
    let N := nearNLinear1012 (K:=K) (k:=k) hw.le
    let D := nearD0Linear1012 (v:=v) (w:=w) α a
    let π := segmentRotation0245 hw
    let B := nearBLinear1012 (K:=K) (w:=w) π color owner
    let Δ := nearEtaDelta1034 (w:=w) π color owner root
    ∃ η : K, η ≠ 0 ∧
      Function.Injective (nearEtaPhysicalRows1057 ℓ D N (N.comp B + η • (N.comp Δ))) := by
  intro l N D π B Δ
  obtain ⟨pick,hp⟩ := near_eta_select_exact_pivot1057 hw hw0 α ha hn a hs ha0
    color owner Δ hb
  exact near_eta_restore_literal1057 l D N (N.comp B) (N.comp Δ) pick hp

#print axioms near_eta_physical_injective1057
end RectangularH3.X2
