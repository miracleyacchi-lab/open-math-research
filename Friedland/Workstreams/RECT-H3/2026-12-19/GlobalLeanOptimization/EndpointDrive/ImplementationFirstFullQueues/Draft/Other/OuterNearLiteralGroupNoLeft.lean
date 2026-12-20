import OuterNearLiteralSlopeWitness
import OuterNearFullOwnerInstall

namespace RectangularH3.PaperOuter44.Receiver
open Matrix RectangularH3.Packet
noncomputable section
variable {I W O : Type} [Fintype I] [Fintype W] [Fintype O]
  [DecidableEq I] [DecidableEq W] {M B C Kf : ℕ}

/-- One actual group: pick the raw slopes and full owner before asking for the
physical correction rows. In particular those rows use this same s,v, not a
separate chart. The callback supplies the product-row identity and annihilation
for the chosen group; neither left independence nor onto is its premise. -/
theorem near_literal_group_no_left
    (e : NearSites I W ↪ Fin M) (i : I)
    (hM : M≤B) (hK : Kf+Fintype.card W=M)
    (z : ListOf M C) (T : Coords C →ₗ[ℂ] ℂ)
    (hZ : ∀ k, T (z ((literalSites e).evaluation k))=1) :
    ∃ (Y : Fin (B-Kf) → Coords B) (f : W ↪ Fin (B-Kf))
      (s v : Fin M → ℂ),
      LinearIndependent ℂ Y ∧
      (∀ w, Y (f w)=standingBand e (Fin.castLEEmb hM) w) ∧
      Function.Injective s ∧
      ∀ (A0 A1 : Matrix O (Fin B × Fin C) ℂ)
        (D : Matrix (CollisionIndex I W) (Fin B × Fin C) ℂ)
        (u : Matrix (CollisionIndex I W) O ℂ)
        (ownerY : O → Coords B) (ownerZ : O → Coords C),
        A0=nearPairRows ownerY ownerZ →
        (∀ o, literalProbe e (Fin.castLEEmb hM) (ownerY o)=0 ∨ T (ownerZ o)=0) →
        D-u*A1=nearPairRows
          (collisionPhysical (literalSites e) (fun j => axis (Fin.castLEEmb hM j)) id s v)
          (fun row => z (Sum.elim (literalSites e).evaluation
            (fun q => (literalSites e).evaluation q.2) row)) →
        (∀ w, Matrix.vecMul w ((D-u*A1)*ownerKernelFrame A0)=0 → w=0) ∧
        ∀ y₀, ∃ x, A0.mulVec x=0 ∧ (D-u*A1).mulVec x=y₀ := by
  obtain ⟨Y,f,hY,hf⟩ := near_full_owner_installed hM hK e i
  obtain ⟨s,v,t,c₀,ε,hs,_,hse,hsp,hve,hvp,hd⟩ := near_literal_slope_witness e
  refine ⟨Y,f,s,v,hY,hf,hs,?_⟩
  intro A0 A1 D u ownerY ownerZ hA0 hOwner hD
  exact collision_actual_selected_onto A0 A1 D u ownerY ownerZ (literalSites e)
    (fun j => axis (Fin.castLEEmb hM j)) z id s v
    (literalProbe e (Fin.castLEEmb hM)) T t c₀ ε hA0 hOwner hD hZ
    (fun k => literal_probe_selected e (Fin.castLEEmb hM) (.inl k))
    (fun w k => literal_probe_selected e (Fin.castLEEmb hM) (.inr (w,k)))
    (literal_probe_anchor e (Fin.castLEEmb hM))
    hse hsp hve hvp hd

#print axioms near_literal_group_no_left
end
end RectangularH3.PaperOuter44.Receiver
