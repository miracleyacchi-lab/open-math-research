import X2MarkedMassSecondary0338
import X2LiteralShortH00245
namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
variable {k B Q Ti C Q' T I J H Z W WP : Type*}
  [Field k] [Infinite k] [Fintype B] [Fintype Ti] [Fintype C] [Fintype Q'] [Fintype T]
  [DecidableEq C] [DecidableEq Q'] [DecidableEq T] [Subsingleton T]
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype W] [Fintype WP]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H] [AddCommGroup Z] [Module k Z]
local notation "Fj" => (C ⊕ (Q' ⊕ T))
local notation "Ej" => (Fj → k)

/-- Actual marked j one-star short (78): consume the physical leading
i bank and actual deleted-third directions, and construct a single
true marked secondary frame with ordinary routine and starred stripes.
The full empty-profile core rank is a proved consequence, not input. -/
theorem x2_plain_marked_geometric_H00338
    (Di : LiteralDonor0134 k B (Q⊕Ti) I J)
    (w : W→B→k) (wp : WP→B→k)
    (Ui : Submodule k H) (P : H→ₗ[k](I→k))
    (d r : ℕ) (hr : r≤d) (hbudget : 2*d-r≤Fintype.card C) (hgt : d<Fintype.card C)
    (s speed : Fj→k) (z : Fj→J→k) (s₀ : k) (star : T)
    (hs : Function.Injective s) (hsep : ∀ c : C,s (.inl c)≠s₀)
    (hA : s₀≠s (.inr (.inr star)))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hRoom : d+1≤finrank k (I→k)) (hK : finrank k (I→k)≤finrank k Ej)
    (hSmall : d-r≤finrank k Ej-finrank k (I→k))
    (hDim : finrank k Ej-d≤finrank k (H⧸Ui))
    (cut : (J→k)→ₗ[k] Z)
    (hz : LinearIndependent k (z ∘ (Sum.inr : Q'⊕T→Fj)))
    (hkill : ∀ l : Q'⊕T,cut (z (.inr l))=0)
    (hLead : LinearIndependent k
      (TensorProduct.map (LinearMap.id : (I→k)→ₗ[k](I→k)) cut ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 Di w wp)) :
    ∃ (a : (Fin (d-r)⊕Fin r)↪C) (b : (Fin (d-r)⊕Fin r)→C) (F : Ej→ₗ[k]H),
      let v := massStripeW1352 (k:=k) a b
      let vc := fun l : Fin r=>v (.inr l)
      let BL : (C→k)→ₗ[k]Ej :=
        {toFun := fun f=>Sum.elim f (fun _=>0)
         map_add' := fun _ _ => by funext i; cases i <;> simp
         map_smul' := fun _ _ => by funext i; cases i <;> simp}
      let Wj := span k (Set.range (BL ∘ v))
      let w₀ := ownerWave0453 (Q:=Q') (S:=T) (fun l=>s (.inl l)) s₀ ∘ v
      let wstar := ownerWave0453 (Q:=Q') (S:=T) (fun l=>s (.inl l)) (s (.inr (.inr star))) ∘ v
      let W₀ := span k (Set.range w₀)
      let Wstar := span k (Set.range wstar)
      let S := span k (Set.range (wstar ∘ Sum.inl))
      (∀t,b t∉Set.range a) ∧ Function.Injective (b ∘ Sum.inl : Fin (d-r)→C) ∧
      Function.Injective F ∧ Function.Surjective (P.comp F) ∧
      (Ui.mkQ.comp F).ker=Wj ∧ Disjoint (P.comp F).ker Wj ∧
      Disjoint (P.comp F).ker W₀ ∧ (P.comp F).ker⊓Wstar=S ∧
      finrank k (BL.range.map (P.comp F)) =
        min (finrank k (I→k)) (finrank k BL.range-finrank k S) ∧
      (let Dj : LiteralDonor0134 k C (Q'⊕T) I J := ⟨s,speed,(P.comp F)∘ownerCoordinate0453,z⟩
      finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w wp s₀ v vc))) =
        Fintype.card (PrimaryMark0134 B Ti W WP)+
          Fintype.card (SecondaryMark0134 Q' T (Fin (d-r)⊕Fin r) (Fin r))) := by
  obtain ⟨a,b,F,hb,hbp,hF,hY,hQ,hW,hW₀,hWs,hB,hRoutine,hStar⟩ :=
    x2_marked_mass_secondary0338 Ui P d r hr hbudget hgt s s₀ star hs hsep hA
      hP hRoom hK hSmall hDim
  let v := massStripeW1352 (k:=k) a b
  let vc : Fin r→C→k := fun l=>v (.inr l)
  let Dj : LiteralDonor0134 k C (Q'⊕T) I J := ⟨s,speed,(P.comp F) ∘ ownerCoordinate0453,z⟩
  have hy (l : Q'⊕T) : LinearIndependent k (secondarySecond0245 Dj s₀ v vc l) := by
    cases l with
    | inl q =>
      have hRec :
          (fun o : Option (Fin (d-r)⊕Fin r) => o.elim
            ((P.comp F) (ownerCoordinate0453 (.inr (.inl q))))
            (fun j => (P.comp F) (ownerWave0453 (Q:=Q') (S:=T) (fun l=>s (.inl l)) s₀ (v j)))) =
          secondarySecond0245 Dj s₀ v vc (.inl q) := by
        funext o i
        cases o with
        | none => rfl
        | some j => exact secondary_wave_read_original0453 (P.comp F) Dj (fun _=>rfl) s₀ (v j) i
      rw [←hRec]
      exact hRoutine q
    | inr t =>
      rw [Subsingleton.elim t star]
      have hRec :
          (fun o : Option (Fin r) => o.elim
            ((P.comp F) (ownerCoordinate0453 (.inr (.inr star))))
            (fun j => (P.comp F) (ownerWave0453 (Q:=Q') (S:=T) (fun l=>s (.inl l))
              (s (.inr (.inr star))) (vc j)))) =
          secondarySecond0245 Dj s₀ v vc (.inr star) := by
        funext o i
        cases o with
        | none => rfl
        | some j =>
          exact secondary_wave_read_original0453 (P.comp F) Dj (fun _=>rfl)
            (s (.inr (.inr star))) (vc j) i
      rw [←hRec]
      exact hStar
  exact ⟨a,b,F,hb,hbp,hF,hY,hQ,hW,hW₀,hWs,hB,
    literal_H0_rank_of_physical_stripes_0245 Di Dj w wp s₀ v vc cut hz hy hkill hLead⟩

#print axioms x2_plain_marked_geometric_H00338
end RectangularH3.X2
