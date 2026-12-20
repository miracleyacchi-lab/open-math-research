import OuterNearLiteralSlopeWitness
import OuterNearRosterInstall
import OuterNearLiteralTransfer
import OuterNearReceiverAxes

namespace RectangularH3.PaperOuter44.Receiver
open Matrix RectangularH3.Packet
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable {a M B C R Kf : ℕ}

/-- A local physical witness using one actual R-label roster. It constructs
a selected product-row family that belongs to the receiver's transfer and
has invertible readback in a literal probe. This is one group, not all
groups on a common chart. -/
theorem near_literal_witness
    (ha : 0<a) (h : Fin a) (e : NearSites I W ↪ Fin M) (i : I)
    (hM : M≤B) (hK : Kf+Fintype.card W=M)
    (src : Fin M ↪ Fin R) (full : Fin (B-Kf) ↪ Fin R)
    (hdisj : ∀ j l, src j ≠ full l)
    (x f : ListOf R a) (z : ListOf R C) (k : Fin C)
    (hx : ∀ j, x (src j)=axis h)
    (hf : ∀ j, f (src j)=axis (nearNext ha h 1))
    (hfull : ∀ j, x (full j)=axis (nearNext ha h 1))
    (hz : ∀ j, z (src ((literalSites e).evaluation j))=axis k) :
    ∃ (y : ListOf R B) (V : ListOf R a) (s : Fin R → ℂ)
      (v : Fin M → ℂ) (p : W ↪ Fin (B-Kf)),
      LinearIndependent ℂ (y ∘ full) ∧ Function.Injective (s ∘ src) ∧
      (∀ w, y (full (p w))=standingBand e (Fin.castLEEmb hM) w) ∧
      let resp := collisionPhysical (literalSites e) y src s v
      let zz : CollisionIndex I W → Coords C :=
        fun q => z (src (Sum.elim (literalSites e).evaluation
          (fun q => (literalSites e).evaluation q.2) q))
      (∀ q, box (axis (nearNext ha h 3)) (resp q) (zz q) ∈ transfer x y z f s V) ∧
      (nearPairRows resp zz * nearPhysicalProbe
        (literalProbe e (Fin.castLEEmb hM)) (nearThirdProbe k)).det ≠ 0 := by
  obtain ⟨y,p,hy,hLI,hband⟩ := near_install_literal_roster e i hM hK src full hdisj
  obtain ⟨s₀,v,t,c₀,ε,hs₀,_,he,hp,hve,hvp,hn⟩ := near_literal_slope_witness e
  let s : Fin R → ℂ := Function.extend src s₀ 0
  let V : ListOf R a := Function.extend src (fun j => v j • axis (nearNext ha h 3)) 0
  have hsEq : s ∘ src = s₀ := Function.extend_comp src.injective _ _
  have hs : Function.Injective (s ∘ src) := by rw [hsEq]; exact hs₀
  have hV (j : Fin M) : V (src j) = v j • axis (nearNext ha h 3) :=
    src.injective.extend_apply _ _ _
  refine ⟨y,V,s,v,p,hLI,hs,hband,?_⟩
  dsimp only
  constructor
  · exact near_literal_group_transfer ha h e (Fin.castLEEmb hM) p
      x f V y z s v src full hx hf hfull hy hband hs hV
  · let Q := literalProbe e (Fin.castLEEmb hM)
    let T := nearThirdProbe k
    have hT (j : I) : T (z (src ((literalSites e).evaluation j)))=1 := by
      rw [hz]
      exact near_third_probe_self k
    rw [near_collision_selected_probe _ (literalSites e) y z src s v Q T rfl hT]
    rw [collision_readback_eq (literalSites e) y src s v Q t c₀ ε]
    · exact hn
    · intro j
      rw [hy]
      exact literal_probe_selected e (Fin.castLEEmb hM) (.inl j)
    · intro w j
      rw [hy]
      exact literal_probe_selected e (Fin.castLEEmb hM) (.inr (w,j))
    · intro w
      rw [hy]
      exact literal_probe_anchor e (Fin.castLEEmb hM) w
    · intro j
      exact (src.injective.extend_apply _ _ _).trans (he j)
    · intro w j
      exact (src.injective.extend_apply _ _ _).trans (hp w j)
    · exact hve
    · exact hvp

#print axioms near_literal_witness
end
end RectangularH3.PaperOuter44.Receiver
