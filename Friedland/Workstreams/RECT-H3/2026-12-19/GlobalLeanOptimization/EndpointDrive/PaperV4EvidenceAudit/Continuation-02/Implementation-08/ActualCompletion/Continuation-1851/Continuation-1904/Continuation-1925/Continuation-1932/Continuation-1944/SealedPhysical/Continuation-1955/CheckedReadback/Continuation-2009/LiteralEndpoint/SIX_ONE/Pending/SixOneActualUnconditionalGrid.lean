import SixOneActualLiteralSubbanks
import SixOneActualPivotPhysicalOutput
import SixOneActualD1ZeroEta
import SixOneActualViaEta
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
noncomputable section

theorem actualD1_grid_unconditional {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U = 6 ∨ U = 7) :
    GridSpan 6 (3*k+s) (2*(3*k+s)+U-1) (4*(3*k+s)-1) := by
  classical
  let D := actualD1AllPivotGuardOnPhysical (U:=U) hk hs
  have hD : D ≠ 0 := actualD1AllPivotGuardOnPhysical_ne hk hs
  obtain ⟨a,v,b,p,ha,hb,hDp,hO,_,Y,frame,hY,hRaw⟩ :=
    actualD1_all_receivers_one_physical hk hs hU D hD
  let x := p ∘ Sum.inl
  let Q := fun g => rawOwnerProjection x g (actualD1OwnerRow hk g)
  let y : ActualD1Label k s → Fin (3*k+s) → ℂ := fun l => (Y l.1 l.2).val
  let z : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ :=
    fun l c => p (Sum.inr (Sum.inl (l,c)))
  let R := fun g => Set.range (actualD1RemovedEmbed k s g)
  let R₀ := actualRemovedLabels (id : ActualD1Label k s → ActualD1Label k s)
    (fun l => l.1+1) (fun l => l.1+2)
  let shift := actualKinematicShift hk a v b
  let base := actualKinematicBase hk a v b
  let vel := actualKinematicVelocity hk a v b
  let same := actualKinematicSame hk a v b
  let w := actualD1GuardWeight hk hs x
  let τ := actualKinematicPacket hk a v b
  let ld := actualD1LiteralDonor (k:=k) (s:=s) hk
  let la := fun g => Function.Embedding.subtype (fun l => l ∉ R g)
  let T := Sigma (fun g : Fin 6 => Fin (d1ActualK k s g) × Fin (d1ActualThirdWidth U g))
  have hqx (g : Fin 6) : Surjective (Q g) := by
    let F := (rawOwnerFrame g).map (eval x)
    have hf : F.det ≠ 0 := by
      change ((rawOwnerFrame g).map (eval x)).det ≠ 0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hO g
    intro t
    let E := actualD1OwnerIndex (s:=s) hk g
    let t' (c : Fin (3*k+s)) := (E.symm c).elim t (fun _ => 0)
    refine ⟨F.mulVec t',?_⟩
    funext j
    change F⁻¹.mulVec (F.mulVec t') (E (Sum.inl j)) = _
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hf.isUnit,Matrix.one_mulVec]
    simp [t']
  have howner := actualD1AllPivotGuardOnPhysical_read hk hs p hDp
  have hp (d : ActualD1Label k s) :=
    actualD1_physical_pivot_lift hk x Y hY d ((actualD1AllPivotGuard_readback hk hs x howner).2.1 d)
  have hp₁ (d : ActualD1Label k s) := (hp d).2 (w d) (actualD1GuardWeight_ker hk hs x howner d)
  have hLocal := actualD1_literal_subbanks_onto hk hs a v b p Y frame hRaw
  have hzero := actualD1_zero_eta_of_subbanks Q y z shift vel same w frame la ld τ
    (actualD1LiteralDonor_target hk a v b) (actualKinematic_off hk a v b) hLocal
  have hR : R=R₀ := actualD1_removed_is_literal k s
  have hFrame : ((g : Sigma (fun v => Fin (d1ActualK k s v))) →
        (Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed
          (fun r => R₀ r.1) z g) ≃ₗ[ℂ] (T → ℂ) := by
    rw [← hR]
    exact literalLimitFrame R z frame
  obtain ⟨hc,hd⟩ := actualKinematic_guards hk a v b ha hb
  apply actualSixOne_grid_of_zero_eta (actualD1CountEquiv hk hs) Q Y z id
    (actualD1Neighbor k s) (fun _ _ => rfl) base shift vel same (fun g => g+1) (fun g => g+2)
    (fun d => (by decide : ∀ g : Fin 6, g+1≠g+2) d.1) hqx (fun d => (hp d).1)
    w (fun d => (hp₁ d).1) (fun d => (hp₁ d).2) hFrame hc hd
  exact hzero
end
end RectangularH3.FirstAxes.SixOne
