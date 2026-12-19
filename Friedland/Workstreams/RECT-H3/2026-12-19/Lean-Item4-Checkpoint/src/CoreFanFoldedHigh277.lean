import CoreFanChargeBridge276
import CoreFanRecordCellCharge275
import CoreFanReserveSlots192

/-! The shared-cell count uses the actual record coordinates:
all nonmarked scalar cells, and the private-column cells on the k
selected rows. No shared cross is counted twice. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap
noncomputable section

abbrev FanFoldedCells277 {p k : ℕ} (mark : Fin k ↪ Fin p) (s B : ℕ) :=
  ReserveNonmark192 mark s ⊕ (Fin k × Fin B)

theorem fan_folded_cell_count277 {p s k B : ℕ} (mark : Fin k ↪ Fin p) (hp : 0<p) :
    Fintype.card (FanFoldedCells277 mark s B) = k*(p+s+B-1) := by
  classical
  unfold FanFoldedCells277 ReserveNonmark192
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,reserveCellCard192]
  have hp' : (p-1)+1=p := by omega
  have ha : (p-1)*k+k=p*k := by
    calc
      _ = ((p-1)+1)*k := by rw [Nat.add_mul,Nat.one_mul]
      _ = p*k := by rw [hp']
  have he : p+s+B-1=(p-1)+s+B := by omega
  rw [he,Nat.mul_add,Nat.mul_add]
  have ht : p*k-k=(p-1)*k := by omega
  rw [ht,mul_comm s k,mul_comm (p-1) k]
  ring

abbrev FanFlagCoords277 (K : Type*) (k w g E : ℕ) :=
  (Fin (E-(w+g)) → Fin (w+g) → K) × (Fin k → Fin w → Fin g → K)

theorem fan_flag_coords_finrank277 {K : Type*} [Field K] (k w g E : ℕ) :
    finrank K (FanFlagCoords277 K k w g E) =
      (w+g)*(E-(w+g))+k*w*g := by
  classical
  unfold FanFlagCoords277
  rw [Module.finrank_prod]
  repeat rw [Module.finrank_pi_fintype]
  simp
  ring

theorem fan_high_net_cost277 {a b k w g : ℕ}
    (hw : w+1≤L a b) (hk : k≤L a b-w) :
    k*w*g+k*(L a b-w-k+1)*g ≤ k*(L a b-k+1)*g := by
  have hb : w+(L a b-w-k+1) ≤ L a b-k+1 := by omega
  rw [← Nat.add_mul,← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)

/-- The record and flag directions are the literal derivatives at a common
incidence. Choosing the independent cell coordinates makes the actual
linearized tests onto even when the flags are moving. -/
theorem fan_high_obstruction277
    {a b c w g k : ℕ}
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hk : k≤L a b-w)
    (hFee : coreFanFee276 a b c w g (k*(L a b-w-k+1)*g))
    {K U T Z Z₀ I H V : Type*} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Z₀] [Module K Z₀]
    (hCell : Fintype.card I=k*(L a b-k+1))
    (owner : I → H) (test : H → V →ₗ[K] (Fin g → K))
    (hTest : ∀ h, Function.Surjective (test h))
    (motion : FanFlagCoords277 K k w g (deficit a b c) →ₗ[K] (I → Fin g → K))
    (record : T →ₗ[K] (I → V)) (flag : T →ₗ[K] Z)
    (gale : U →ₗ[K] T) (vertical : record.comp gale=0)
    (hRecord : Function.Surjective record)
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : flag.comp gale=chart.toLinearMap.comp dZ)
    (actual : T →ₗ[K] ((I → V) × FanFlagCoords277 K k w g (deficit a b c)))
    (hActual : (coreCellLinearize275 owner test motion).comp actual=0)
    (forget : ((I → V) × FanFlagCoords277 K k w g (deficit a b c)) →ₗ[K] (I → V) × Z)
    (hForget : forget.comp actual=record.prod flag)
    (hCharge : 1+expected a b c*w ≤ finrank K (LinearMap.range dZ)+c*(w+g)) :
    CoreFanChargedObstruction206 a b c := by
  apply coreFan_obstruction_of_pointwise276 hw hwL hg hE hFee record flag gale vertical hRecord
    dZ chart hChart (coreCellLinearize275 owner test motion)
    (core_cell_linearize_onto275 owner test hTest motion) actual hActual forget hForget (k*w*g)
    hCharge
  · rw [Module.finrank_prod,fan_flag_coords_finrank277,Nat.add_assoc]
  · rw [core_cell_charge_count275,hCell]
    exact fan_high_net_cost277 (by omega : w+1≤L a b) hk

#print axioms fan_folded_cell_count277
#print axioms fan_high_obstruction277
end
end RectangularH3.FortyEight.SmallWide
