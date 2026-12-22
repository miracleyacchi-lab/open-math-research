import X2OwnerWave0453
import X2MarkedDiagonal1352

namespace RectangularH3.X2
open LinearMap Module Submodule

universe u
variable {k B Q T U : Type*} [Field k] [Fintype B]
local notation "F" => (B ⊕ (Q ⊕ T))
local notation "Dom" => (F → k)

theorem x2_starless_wave_diag2253 (s : F → k) (s₀ : k) (v : B → k) :
    ownerWave0453 (Q:=Q) (S:=T) (fun l => s (.inl l)) s₀ v =
      -(coordinateDiagonal (slopeDiagonal0113 s s₀)) (Sum.elim v (fun _ => 0)) := by
  classical
  funext l
  simp only [ownerWave0453, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases l with
  | inl l =>
    congr 1
    rw [Finset.sum_eq_single l]
    · simp [ownerCoordinate0453,coordinateDiagonal,slopeDiagonal0113,mul_comm]
    · intro j _ hj
      have hj' : (Sum.inl j : F) ≠ Sum.inl l := fun e => hj (Sum.inl.inj e)
      simp [ownerCoordinate0453,Ne.symm hj']
    · simp
  | inr l =>
    simp [ownerCoordinate0453,coordinateDiagonal]


/-- The routine stripe has the same original basis mapped by the
actual off-anchor diagonal, which is injective on basic support. -/
theorem x2_starless_wave_independent2253
    (s : F→k) (s₀ : k) (v : U→B→k) (hv : LinearIndependent k v)
    (hsep : ∀ b : B,s (.inl b)≠s₀) :
    LinearIndependent k (ownerWave0453 (Q:=Q) (S:=T) (fun l => s (.inl l)) s₀ ∘ v) := by
  let lift : (B→k) →ₗ[k] Dom :=
    { toFun := fun v => Sum.elim v (fun _ => 0)
      map_add' := fun x y => funext fun i => by
        cases i <;> simp
      map_smul' := fun c x => funext fun i => by
        cases i <;> simp }
  have hInj : Function.Injective lift := by
    intro x y h
    exact funext (fun b => congrFun h (.inl b))
  have hphys := marked_physical_diagonal_read1352 s s₀ hsep
  let L := -((markedPhysicalDiagonal1352 s s₀).comp lift)
  have hLI : LinearIndependent k (L ∘ v) := by
    apply hv.map'
    apply LinearMap.ker_eq_bot.mpr
    intro x y h
    apply hInj
    apply hphys.1
    exact neg_injective h
  have hEq : L ∘ v = ownerWave0453 (Q:=Q) (S:=T) (fun l => s (.inl l)) s₀ ∘ v := by
    funext j
    change -(markedPhysicalDiagonal1352 s s₀) (lift (v j)) = _
    rw [hphys.2 (lift (v j)) (fun _ => rfl)]
    exact (x2_starless_wave_diag2253 s s₀ (v j)).symm
  rwa [hEq] at hLI

#print axioms x2_starless_wave_diag2253
#print axioms x2_starless_wave_independent2253
end RectangularH3.X2
