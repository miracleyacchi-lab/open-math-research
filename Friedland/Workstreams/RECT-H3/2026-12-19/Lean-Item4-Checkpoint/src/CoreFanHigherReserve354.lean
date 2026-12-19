import CoreFanHigherSpanning353

/-! One genuine HIGHER endpoint and its private reserve on the same physical
configuration. The first h rows are fixed up to the displayed run-specific
basis changes; this result doesn't assert dominance of those h graphs. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

theorem higherOneMarked_post354 {I V D H : Type} [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup H] [Module ℂ H]
    (base : (I → V) →ₗ[ℂ] D) (G : D →ₗ[ℂ] H)
    (first : I) (donor : ℕ → I) (A : ℕ → Module.End ℂ V) (N : ℕ) :
    higherOneMarkedRows214 (G.comp base) first donor A N =
      G.comp (higherOneMarkedRows214 base first donor A N) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [higherOneMarkedRows214,ih]
    apply LinearMap.ext
    intro x
    simp only [higherRowAppend214,LinearMap.comp_apply,higherPlainAppend_apply211]
    change _ = G (higherPlainAppend211 (higherOneMarkedRows214 base first donor A n)
      (higherChange208 (higherLastRow214 first n) (higherOldRow214 (donor n) n) (A n))
      ((higherOptionRows213 (K:=ℂ)).symm x))
    rw [higherPlainAppend_apply211]
    rfl

abbrev HigherUpperRows354 (m : ℕ) := HigherRows213 (Option (Fin m)) m
abbrev HigherUpperOut354 (m B D : ℕ) := (Fin m × Fin B) ⊕ Fin D
abbrev HigherUpperProj354 (m d D : ℕ) :=
  HigherV216 ℂ d →ₗ[ℂ] ((Fin m → HigherV216 ℂ d) × (Fin D → ℂ))

def higherUpperCore354 {m p : ℕ} (e : HigherUpperRows354 m ≃ Fin p)
    (u : Fin (m+1) ≃ Option (Fin m)) : Fin (m+1) ↪ Fin p :=
  u.toEmbedding.trans ((higherPrefixEmbedding352 (m:=m) (N:=m)).trans e.toEmbedding)

def higherUpperAgrees354 {m d D p E : ℕ}
    (e : HigherUpperRows354 m ≃ Fin p) (u : Fin (m+1) ≃ Option (Fin m))
    (F : HigherUpperProj354 m d D)
    (W : CoreFanBaseWitness199 (B:=d+1) (E:=E) (HigherUpperOut354 m (d+1) D)
      (higherUpperCore354 e u)) (pt : HigherEndpointIndex210 (Fin m) d → ℂ) : Prop :=
  ∃ M : Fin m → HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d,
    let A := higherEndpointChanges216 (higherEndpointOrigin216 F M) pt
    let f := higherOneMarkedRows214 (higherFirstBase216 F M) none (higherDonor216 m) A m
    W.M = higherRowsMatrix351 e (higherOutRead353.toLinearMap.comp f) ∧
    ∀ v, (W.M (e (higherLastRow214 (none : Option (Fin m)) m))).mulVecLin v =
      higherOutRead353 ((fun i => M i ((Matrix.of (fun a b => pt (i,a,b))).toLin' v)),(F v).2)

theorem higherUpper_fiber354 [IsAlgClosed ℂ] {m d D p E s T : ℕ}
    (e : HigherUpperRows354 m ≃ Fin p) (u : Fin (m+1) ≃ Option (Fin m))
    (F : HigherUpperProj354 m d D)
    (onto : Function.Surjective (higherProjection211 F))
    (inj : ∀ i, Function.Injective ((higherBlock211 F i).comp (higherProjection211 F).ker.subtype))
    (hQ : m*(d+1)+D=E) (hE : E≤p*(d+1))
    (mark : Fin (m+2) ↪ Fin p) (hT : m+2≤T)
    (cap : T*(m+1)≤d+1)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-(m+2)))
    (guard : MvPolynomial (ScalarGuardIndex199 mark s (HigherUpperOut354 m (d+1) D) ⊕
      HigherEndpointIndex210 (Fin m) d) ℂ) (hg : guard≠0) :
    ∃ x pt, coreFanRealizes199 mark (higherUpperAgrees354 (E:=E) e u F) x pt ∧
      eval (Sum.elim x pt) guard ≠ 0 := by
  let Ag := higherUpperAgrees354 (E:=E) e u F
  let base (pt : HigherEndpointIndex210 (Fin m) d → ℂ) := ∃ W, Ag W pt
  have hCard : Fintype.card (HigherUpperOut354 m (d+1) D)=E := by simpa using hQ
  have hDense (P : MvPolynomial (HigherEndpointIndex210 (Fin m) d) ℂ) (hP : P≠0) :
      ∃ pt, base pt ∧ eval pt P≠0 := by
    obtain ⟨M,pt,hpt,hRows,hEnd⟩ := higherEndpoints_exact217 F onto inj P hP
    let A := higherEndpointChanges216 (higherEndpointOrigin216 F M) pt
    let base₀ := higherFirstBase216 F M
    let Iso : ((Fin m → HigherV216 ℂ d) × (Fin D → ℂ)) ≃ₗ[ℂ]
        (HigherUpperOut354 m (d+1) D → ℂ) := higherOutRead353
    let base₁ := Iso.toLinearMap.comp base₀
    let f := higherOneMarkedRows214 base₀ none (higherDonor216 m) A m
    let f' := higherOneMarkedRows214 base₁ none (higherDonor216 m) A m
    have hpost : f' = Iso.toLinearMap.comp f := higherOneMarked_post354 base₀ Iso.toLinearMap _ _ _ _
    have hRows' : HigherAllProducts213 f' := by
      rw [hpost]
      exact higherProducts_postEquiv218 f Iso hRows
    obtain ⟨W,hw⟩ := higherRowWitness_spanning353 e u base₁ none (higherDonor216 m) A
      (Iso.surjective.comp (higherFirstBase_onto353 F M onto)) hCard hRows'
    refine ⟨pt,⟨W,M,?_,?_⟩,hpt⟩
    · exact hw.trans (congrArg (higherRowsMatrix351 e) hpost)
    · intro v
      rw [hw]
      change (higherRowsMatrix351 e f' (e (higherLastRow214 (none : Option (Fin m)) m))).mulVecLin v = _
      rw [hpost,higherRowsMatrix_row351,LinearMap.comp_apply,e.symm_apply_apply]
      exact congrArg Iso (hEnd v)
  obtain ⟨x,pt,_,_,hR,hG⟩ := coreFan_same_base199 mark hT cap extra hCard hE
    base 1 one_ne_zero Ag hDense (fun _ h _ => h) guard hg
  exact ⟨x,pt,hR,hG⟩

#print axioms higherUpper_fiber354
end
end RectangularH3.FortyEight.SmallWide
