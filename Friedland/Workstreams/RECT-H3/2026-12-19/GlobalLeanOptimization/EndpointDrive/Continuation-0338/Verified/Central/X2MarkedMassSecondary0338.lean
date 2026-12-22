import X2MarkedSecondaryPhysical0338
import X2MarkedWaveSpan0338
import X2ActualMassLabelsKernel1949
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k B Q T I H : Type*} [Field k] [Infinite k]
  [Fintype B] [Fintype Q] [Fintype T] [Fintype I]
  [DecidableEq B] [DecidableEq Q] [DecidableEq T]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "F" => (B ⊕ (Q ⊕ T))
local notation "Dom" => (F → k)

/-- Construct the genuine marked-j mass pairs on their literal basic
labels, choose one receiver projection, and retain all routine/star
stripe independences. The outgoing (77) kernel is supplied by the
accepted actual mass-label construction, not assumed as new input. -/
theorem x2_marked_mass_secondary0338
    (Ui : Submodule k H) (P : H→ₗ[k](I→k))
    (d r : ℕ) (hr : r≤d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (s : F→k) (s₀ : k) (tstar : T) (hs : Function.Injective s)
    (hsep : ∀ b : B,s (.inl b)≠s₀) (hA : s₀≠s (.inr (.inr tstar)))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hRoom : d+1≤finrank k (I→k))
    (hK : finrank k (I→k)≤finrank k Dom)
    (hSmall : d-r≤finrank k Dom-finrank k (I→k))
    (hDim : finrank k Dom-d≤finrank k (H⧸Ui)) :
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B) (J : Dom→ₗ[k]H),
      let v := massStripeW1352 (k:=k) a b
      let BL : (B→k)→ₗ[k]Dom :=
        {toFun := fun f=>Sum.elim f (fun _=>0)
         map_add' := fun _ _ => by funext i; cases i <;> simp
         map_smul' := fun _ _ => by funext i; cases i <;> simp}
      let W := span k (Set.range (BL ∘ v))
      let w₀ := ownerWave0453 (Q:=Q) (S:=T) (fun l=>s (.inl l)) s₀ ∘ v
      let wstar := ownerWave0453 (Q:=Q) (S:=T) (fun l=>s (.inl l)) (s (.inr (.inr tstar))) ∘ v
      let W₀ := span k (Set.range w₀)
      let Wstar := span k (Set.range wstar)
      let S := span k (Set.range (wstar ∘ Sum.inl))
      (∀t,b t∉Set.range a) ∧ Function.Injective (b ∘ Sum.inl : Fin (d-r)→B) ∧
      Function.Injective J ∧ Function.Surjective (P.comp J) ∧
      LinearMap.ker (Ui.mkQ.comp J)=W ∧ Disjoint (P.comp J).ker W ∧
      Disjoint (P.comp J).ker W₀ ∧ (P.comp J).ker⊓Wstar=S ∧
      finrank k (BL.range.map (P.comp J)) =
        min (finrank k (I→k)) (finrank k BL.range-finrank k S) ∧
      (∀q : Q,LinearIndependent k (fun o : Option (Fin (d-r)⊕Fin r) => o.elim
        ((P.comp J) (ownerCoordinate0453 (.inr (.inl q))))
        (fun j=>(P.comp J) (w₀ j)))) ∧
      LinearIndependent k (fun o : Option (Fin r) => o.elim
        ((P.comp J) (ownerCoordinate0453 (.inr (.inr tstar))))
        (fun j=>(P.comp J) (wstar (.inr j)))) := by
  classical
  let m := finrank k Dom-finrank k (I→k)
  have hCap : d+m≤Fintype.card F := by
    have h : finrank k Dom = Fintype.card F := Module.finrank_fintype_fun_eq_card k
    dsimp[m]
    omega
  obtain ⟨a,b,hb,hpair,N,hN,hSN,hNW,hN0,hNs⟩ :=
    actual_mass_labels_kernel1949 d r m hr hbudget hgt hCap hSmall s s₀ _ hs hsep hA
  let v := massStripeW1352 (k:=k) a b
  let lift : (B→k)→ₗ[k]Dom :=
    {toFun := fun f=>Sum.elim f (fun _=>0)
     map_add' := fun _ _ => by funext i; cases i <;> simp
     map_smul' := fun _ _ => by funext i; cases i <;> simp}
  let W := span k (Set.range (lift ∘ v))
  let WP := span k (Set.range (fun u : Fin (d-r)=>lift (v (.inl u))))
  let D₀ := coordinateDiagonal (slopeDiagonal0113 s s₀)
  let Ds := coordinateDiagonal (slopeDiagonal0113 s (s (.inr (.inr tstar))))
  let S := WP.map Ds
  have hSW : Disjoint S W := hNW.mono_left hSN
  have hS0 : Disjoint S (W.map D₀) := (disjoint_iff.mpr hN0).mono_left hSN
  have hEq0 := marked_wave_span_eq0338 s s₀ v
  have hEqS := marked_wave_span_eq0338 s (s (.inr (.inr tstar))) (v ∘ Sum.inl)
  have hLI : LinearIndependent k v := mass_stripe_primary_independent1352 a b hb
  have hLift : Function.Injective lift := fun x y h=>funext (fun b=>congrFun h (.inl b))
  have hW : finrank k W=d := by
    rw [finrank_span_eq_card (hLI.map' lift (LinearMap.ker_eq_bot.mpr hLift))]
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hr]
  have hDimW : finrank k (Dom⧸W)≤finrank k (H⧸Ui) := by
    have h := W.finrank_quotient_add_finrank
    omega
  have hSepS (b : B) : s (.inl b)≠s (.inr (.inr tstar)) := fun e=>Sum.inl_ne_inr (hs e)
  have hRoom' : Fintype.card (Fin (d-r)⊕Fin r)+1≤finrank k (I→k) := by
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hr] using hRoom
  have hSmall' : Fintype.card (Fin (d-r))≤finrank k Dom-finrank k (I→k) := by simpa using hSmall
  obtain ⟨J,hJI,hJsur,hQ,hNW',hNW₀,hNstar,hBasic,hRoutine,hStar⟩ :=
    x2_plain_marked_secondary_physical0338 Ui P s s₀ tstar v hLI hsep hSepS hP hRoom' hK hSmall'
      (by rw [Function.comp_assoc,hEqS]; exact hSW)
      (by rw [hEq0,Function.comp_assoc,hEqS]; exact hS0) hDimW
  exact ⟨a,b,J,hb,hpair,hJI,hJsur,hQ,hNW',hNW₀,hNstar,hBasic,hRoutine,hStar⟩

#print axioms x2_marked_mass_secondary0338
end RectangularH3.X2
