import X2JointFrameAvoidance0245
import X2ExceptionalFrame0134

namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k E H V Q : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Finite Q]

/-- The starless receiver needs one common kernel avoiding the incoming
intersection, the actual derivative span, and each ordinary extension.
The enlarged span has only one additional direction. -/
theorem x2_starless_projection2253
    (Ui : Submodule k H) (P : H →ₗ[k] V)
    (W W₀ : Submodule k E) (o : Q → E)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hDim : finrank k (E ⧸ W) = finrank k (H ⧸ Ui))
    (hK : finrank k V ≤ finrank k E)
    (hW : finrank k W ≤ finrank k V)
    (hW₀ : finrank k W₀+1 ≤ finrank k V) :
    ∃ F : E →ₗ[k] H, Function.Injective F ∧ Function.Surjective (P.comp F) ∧
      Ui ⊓ F.range = W.map F ∧
      Disjoint (P.comp F).ker W ∧ Disjoint (P.comp F).ker W₀ ∧
      ∀ q,Disjoint (P.comp F).ker (W₀ ⊔ k ∙ o q) := by
  let A : Option Q → Submodule k E := fun q => q.elim W₀ (fun q => W₀ ⊔ k ∙ o q)
  have hA (q : Option Q) : finrank k (A q) ≤ finrank k V := by
    cases q with
    | none => exact (Nat.le_succ _).trans hW₀
    | some q =>
      have hO : finrank k (k ∙ o q) ≤ 1 := by
        by_cases ho : o q=0
        · rw [ho,span_zero_singleton,finrank_bot]; omega
        · rw [finrank_span_singleton ho]
      exact (finrank_add_le_finrank_add_finrank _ _).trans
        ((Nat.add_le_add_left hO _).trans hW₀)
  have hX : finrank k (⊥ ⊔ W : Submodule k E) +
      (finrank k E-finrank k V-finrank k (⊥ : Submodule k E)) ≤ finrank k E := by
    have he : (⊥ ⊔ W : Submodule k E) = W := sup_eq_right.mpr bot_le
    rw [he,finrank_bot,Nat.sub_zero]
    omega
  have hAX (q : Option Q) : finrank k (⊥ ⊔ A q : Submodule k E) +
      (finrank k E-finrank k V-finrank k (⊥ : Submodule k E)) ≤ finrank k E := by
    have he : (⊥ ⊔ A q : Submodule k E) = A q := sup_eq_right.mpr bot_le
    rw [he,finrank_bot,Nat.sub_zero]
    have h := hA q
    omega
  let tests : Option (Option Q) → Submodule k E := fun q => q.elim W A
  have htests (q : Option (Option Q)) : finrank k (⊥ ⊔ tests q : Submodule k E) +
      (finrank k E-finrank k V) ≤ finrank k E := by
    cases q with
    | none =>
      change finrank k (⊥ ⊔ W : Submodule k E) + (finrank k E-finrank k V) ≤ finrank k E
      simpa only [finrank_bot,Nat.sub_zero] using hX
    | some q =>
      change finrank k (⊥ ⊔ A q : Submodule k E) + (finrank k E-finrank k V) ≤ finrank k E
      simpa only [finrank_bot,Nat.sub_zero] using hAX q
  obtain ⟨N,_,hN,hInf⟩ := extend_prescribed_intersections_0245
    (⊥ : Submodule k E) tests (finrank k E-finrank k V) htests
  have hNW : Disjoint N W := disjoint_iff.mpr ((hInf none).trans (bot_inf_eq _))
  have hNV : finrank k (E ⧸ N) = finrank k V := by
    have h := N.finrank_quotient_add_finrank
    simp only [finrank_bot,zero_add] at hN
    omega
  let e := LinearEquiv.ofFinrankEq (E ⧸ N) V hNV
  let Y := e.toLinearMap.comp N.mkQ
  have hY : Function.Surjective Y := e.surjective.comp N.mkQ_surjective
  have hKY : Y.ker = N := by
    ext x
    change e (N.mkQ x)=0 ↔ x∈N
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero N
  have hYWi : Function.Injective (Y.comp W.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxy : (x:E)∈Y.ker := hx
    have hxn : (x:E)∈N := hKY ▸ hxy
    exact Subtype.ext (Submodule.disjoint_def.mp hNW _ hxn x.2)
  obtain ⟨l,hl⟩ := (P.comp Ui.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hP)
  let lift : W →ₗ[k] Ui := l.comp (Y.comp W.subtype)
  have hLift : (P.comp Ui.subtype).comp lift = Y.comp W.subtype := by
    ext x
    exact LinearMap.congr_fun hl (Y (x:E))
  obtain ⟨F,hI,hFY,_,hF,_⟩ :=
    exceptional_donor_frame_0134 Ui P Y W ⊥ lift hP hLift hYWi hDim bot_le
  refine ⟨F,hI,?_,hF,?_,?_,?_⟩
  · rwa [hFY]
  · rwa [hFY,hKY]
  · rw [hFY,hKY]
    exact disjoint_iff.mpr ((hInf (some none)).trans (bot_inf_eq _))
  · intro q
    rw [hFY,hKY]
    exact disjoint_iff.mpr ((hInf (some (some q))).trans (bot_inf_eq _))

#print axioms x2_starless_projection2253
end RectangularH3.X2
