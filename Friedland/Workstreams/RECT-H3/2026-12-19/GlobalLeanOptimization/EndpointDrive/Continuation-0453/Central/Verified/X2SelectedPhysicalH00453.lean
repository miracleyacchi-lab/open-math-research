import X2OwnerWave0453
import X2LiteralShortH00245
import X2SelectedPhysical77Stripes0412

namespace RectangularH3.X2
open Module Submodule LinearMap

universe uW
variable {k C Q T I J : Type*} [Field k]
variable {U UC : Type uW}

/-- On each original coefficient label, keep the original slope, speed,
and third vector, and use the very same physical P ∘ Ψ on the second factor. -/
noncomputable def ownerLiteralDonor0453
    (slope speed : C ⊕ (Q ⊕ T) → k) (z : C ⊕ (Q ⊕ T) → J → k)
    (Y : (C ⊕ (Q ⊕ T) → k) →ₗ[k] (I → k)) :
    LiteralDonor0134 k C (Q ⊕ T) I J :=
  ⟨slope,speed,Y ∘ ownerCoordinate0453,z⟩

theorem canonical_owner_readback0453
    [Fintype C]
    (slope speed : C ⊕ (Q ⊕ T) → k) (z : C ⊕ (Q ⊕ T) → J → k)
    (Y : (C ⊕ (Q ⊕ T) → k) →ₗ[k] (I → k))
    (s₀ : k) (v : U → C → k) (vc : UC → C → k) :
    (∀ q : Q,
      (fun o : Option U => o.elim
        (Y (ownerCoordinate0453 (.inr (.inl q))))
        (fun u => Y (ownerWave0453 (fun l => slope (.inl l)) s₀ (v u)))) =
        secondarySecond0245 (ownerLiteralDonor0453 slope speed z Y) s₀ v vc (.inl q)) ∧
    (∀ t : T,
      (fun o : Option UC => o.elim
        (Y (ownerCoordinate0453 (.inr (.inr t))))
        (fun u => Y (ownerWave0453 (fun l => slope (.inl l)) (slope (.inr (.inr t))) (vc u)))) =
        secondarySecond0245 (ownerLiteralDonor0453 slope speed z Y) s₀ v vc (.inr t)) := by
  constructor
  · intro q
    funext o i
    cases o with
    | none => rfl
    | some u =>
      exact secondary_wave_read_original0453 Y
        (ownerLiteralDonor0453 slope speed z Y) (fun _ => rfl) s₀ (v u) i
  · intro t
    funext o i
    cases o with
    | none => rfl
    | some u =>
      exact secondary_wave_read_original0453 Y
        (ownerLiteralDonor0453 slope speed z Y) (fun _ => rfl) (slope (.inr (.inr t))) (vc u) i

/-- Every derivative preimage is supported only on the same basic labels:
the original ordinary extra label remains outside the derivative span. -/
theorem owner_extra_outside_wave_span0453 [Fintype C]
    (slope : C → k) (s : k) (v : U → C → k) (mark : Q ⊕ T) :
    ownerCoordinate0453 (k:=k) (Sum.inr mark : C ⊕ (Q ⊕ T)) ∉
      Submodule.span k (Set.range (fun u => ownerWave0453 (Q:=Q) (S:=T) slope s (v u))) := by
  classical
  let eval := LinearMap.proj (R:=k) (φ:=fun _ : C ⊕ (Q ⊕ T) => k) (Sum.inr mark)
  have h : Submodule.span k
      (Set.range (fun u => ownerWave0453 (Q:=Q) (S:=T) slope s (v u))) ≤
      LinearMap.ker eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    change ownerWave0453 (Q:=Q) (S:=T) slope s (v u) (.inr mark) = 0
    simp [ownerWave0453,ownerCoordinate0453]
  intro hm
  have he : ownerCoordinate0453 (k:=k) (Sum.inr mark : C ⊕ (Q ⊕ T)) (.inr mark) = 0 := h hm
  simp [ownerCoordinate0453] at he

end RectangularH3.X2
#print axioms RectangularH3.X2.canonical_owner_readback0453
#print axioms RectangularH3.X2.owner_extra_outside_wave_span0453

namespace RectangularH3.X2
open Module Submodule LinearMap TensorProduct

universe uWcore
variable {k B Q T C Q' S I J H Z W WP : Type*} [Field k] [Infinite k]
variable {U UC : Type uWcore}
variable [AddCommGroup H] [Module k H] [FiniteDimensional k H]
variable [AddCommGroup Z] [Module k Z]
variable [Fintype I] [Fintype J] [DecidableEq J]
variable [Fintype C] [Fintype Q'] [Fintype S] [Fintype U] [Fintype UC]
variable [Fintype B] [Fintype T] [Fintype W] [Fintype WP]

local notation "E" => (C ⊕ (Q' ⊕ S) → k)
local notation "V" => (I → k)

noncomputable abbrev regOrd0453 (q : Q') : E := ownerCoordinate0453 (.inr (.inl q))
noncomputable abbrev starOrd0453 (t : S) : E := ownerCoordinate0453 (.inr (.inr t))
noncomputable abbrev regDiff0453
    (slope : C ⊕ (Q' ⊕ S) → k) (s₀ : k) (v : U → C → k) (_q : Q') : U → E :=
  fun u => ownerWave0453 (fun l => slope (.inl l)) s₀ (v u)
noncomputable abbrev starDiff0453
    (slope : C ⊕ (Q' ⊕ S) → k) (vc : UC → C → k) (t : S) : UC → E :=
  fun u => ownerWave0453 (fun l => slope (.inl l)) (slope (.inr (.inr t))) (vc u)

variable (slope : C ⊕ (Q' ⊕ S) → k) (s₀ : k) (v : U → C → k) (vc : UC → C → k)

local notation "ro" => (regOrd0453 (k:=k) (C:=C) (S:=S))
local notation "so" => (starOrd0453 (k:=k) (C:=C) (Q':=Q'))
local notation "rd" => (regDiff0453 slope s₀ v)
local notation "sd" => (starDiff0453 slope vc)

/-- True (78) rank in the same receiver from the selected original owner
frame, not from a freely supplied rank or secondary-factor independence. -/
theorem selected_physical_H0_rank0453
    (D : LiteralDonor0134 k B (Q ⊕ T) I J)
    (w : W → B → k) (ws : WP → B → k)
    (speed : C ⊕ (Q' ⊕ S) → k) (z : C ⊕ (Q' ⊕ S) → J → k)
    (Ui : Submodule k H) (P : H →ₗ[k] V) (Wbasis Kill Basic : Submodule k E)
    (starBig : S → Submodule k E)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hDim : finrank k (E ⧸ Wbasis) = finrank k (H ⧸ Ui))
    (hSW : Disjoint Kill Wbasis)
    (hK : finrank k Kill + finrank k V ≤ finrank k E)
    (hW : finrank k (Kill ⊔ Wbasis : Submodule k E) ≤ finrank k Kill + finrank k V)
    (hRdim : ∀ q, finrank k (Kill ⊔
      (Submodule.span k (Set.range (rd q)) ⊔ k ∙ ro q) : Submodule k E)
      ≤ finrank k Kill + finrank k V)
    (hTdim : ∀ t, finrank k (starBig t ⊔ k ∙ so t : Submodule k E)
      ≤ finrank k Kill + finrank k V)
    (hRI : ∀ q, LinearIndependent k (rd q))
    (hRN : ∀ q, Disjoint Kill (Submodule.span k (Set.range (rd q)) ⊔ k ∙ ro q))
    (hStarB : ∀ t, starBig t ≤ Basic)
    (hStarS : ∀ t, Kill ≤ starBig t)
    (hCB : ∀ t, Submodule.span k (Set.range (sd t)) ≤ starBig t)
    (hCS : ∀ t, Disjoint Kill (Submodule.span k (Set.range (sd t))))
    (hTO : ∀ t, so t ∉ Basic)
    (hTI : ∀ t, LinearIndependent k (sd t))
    (third : (J → k) →ₗ[k] Z)
    (hz : LinearIndependent k (z ∘ (Sum.inr : Q' ⊕ S → _)))
    (hkill : ∀ j : Q' ⊕ S, third (z (.inr j)) = 0)
    (hLead : LinearIndependent k (TensorProduct.map
        (LinearMap.id : V →ₗ[k] V) third ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D w ws)) :
    ∃ F : E →ₗ[k] H, Function.Injective F ∧ Function.Surjective (P.comp F) ∧
      Ui ⊓ LinearMap.range F = Wbasis.map F ∧ Kill ≤ LinearMap.ker (P.comp F) ∧
      finrank k (Submodule.span k (Set.range (literalCoreColumn0134 D
        (ownerLiteralDonor0453 slope speed z (P.comp F)) w ws s₀ v vc))) =
      Fintype.card (PrimaryMark0134 B T W WP) + Fintype.card (SecondaryMark0134 Q' S U UC) := by
  classical
  obtain ⟨F,hFI,hFS,hFU,hFK,hr,ht⟩ :=
    selected_physical_77_stripes0412 Ui P Wbasis Kill Basic ro rd so sd starBig hP hDim hSW
      hK hW hRdim hTdim hRI (fun q => owner_extra_outside_wave_span0453 _ _ _ (.inl q)) hRN hStarB hStarS hCB hCS hTO hTI
  refine ⟨F,hFI,hFS,hFU,hFK,?_⟩
  let D' := ownerLiteralDonor0453 slope speed z (P.comp F)
  obtain ⟨hR,hT⟩ := canonical_owner_readback0453 slope speed z (P.comp F) s₀ v vc
  have hy (j : Q' ⊕ S) : LinearIndependent k (secondarySecond0245 D' s₀ v vc j) := by
    cases j with
    | inl q =>
      rw [← hR q]
      exact hr q
    | inr t =>
      rw [← hT t]
      exact ht t
  exact literal_H0_rank_of_physical_stripes_0245 D D' w ws s₀ v vc third hz hy hkill hLead

end RectangularH3.X2
#print axioms RectangularH3.X2.selected_physical_H0_rank0453
