import X2PlainStarlessSecondaryPhysical0013
import X2LiteralShortH00245

namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct

universe u
variable {k B Q C Q' T I J H Z W WP : Type*} {U UC : Type u}
  [Field k] [Infinite k] [Fintype B] [Fintype C] [Fintype Q'] [Fintype T] [Fintype U]
  [Fintype UC] [Fintype I] [Fintype J] [DecidableEq J] [Fintype W] [Fintype WP] [IsEmpty T]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H] [AddCommGroup Z] [Module k Z]
local notation "Fj" => (C ⊕ (Q' ⊕ T))
local notation "Ej" => (Fj → k)

/-- Consume the actual leading and deleted-third data of the i owner.
The secondary rank is supplied by one original j frame, not assumed,
and that frame is retained with its actual incoming and outgoing
kernel information for subsequent admission into the native chart. -/
theorem x2_plain_starless_geometric_H02253
    {Ti : Type*} [Fintype Ti]
    (Di : LiteralDonor0134 k B (Q⊕Ti) I J)
    (w : W→B→k) (wp : WP→B→k)
    (Ui : Submodule k H) (P : H →ₗ[k] (I→k))
    (s d : Fj→k) (z : Fj→J→k) (s₀ : k) (v : U→C→k) (vc : UC→C→k)
    (hv : LinearIndependent k v) (hsep : ∀ c : C,s (.inl c) ≠ s₀)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hRoom : Fintype.card U+1≤finrank k (I→k)) (hK : finrank k (I→k)≤finrank k Ej)
    (cut : (J→k)→ₗ[k] Z)
    (hz : LinearIndependent k (z ∘ (Sum.inr : Q'⊕T→Fj)))
    (hkill : ∀ l : Q'⊕T,cut (z (.inr l))=0)
    (hLead : LinearIndependent k
      (TensorProduct.map (LinearMap.id : (I→k)→ₗ[k](I→k)) cut ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 Di w wp)) :
    let lift : (C→k) → Ej := fun f => Sum.elim f (fun _ => 0)
    let Wj := span k (Set.range (lift ∘ v))
    let D₀ := coordinateDiagonal (slopeDiagonal0113 s s₀)
    finrank k (Ej ⧸ Wj) = finrank k (H ⧸ Ui) →
    ∃ F : Ej→ₗ[k] H, Function.Injective F ∧ Function.Surjective (P.comp F) ∧
      Ui ⊓ F.range = Wj.map F ∧ (Ui.mkQ.comp F).ker = Wj ∧
      (P.ker.mkQ.comp F).ker = (P.comp F).ker ∧
      Disjoint (P.comp F).ker Wj ∧ Disjoint (P.comp F).ker (Wj.map D₀) ∧
      (let Dj : LiteralDonor0134 k C (Q'⊕T) I J :=
        ⟨s,d,(P.comp F) ∘ ownerCoordinate0453,z⟩
      finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w wp s₀ v vc))) =
        Fintype.card (PrimaryMark0134 B Ti W WP) + Fintype.card (SecondaryMark0134 Q' T U UC)) := by
  intro lift Wj D₀ hDim
  obtain ⟨F,hF,hY,hInt,hW,hW₀,hPhy⟩ :=
    x2_plain_starless_secondary_physical0013 Ui P s s₀ v hv hsep hP hRoom hK hDim
  let Dj : LiteralDonor0134 k C (Q'⊕T) I J := ⟨s,d,(P.comp F) ∘ ownerCoordinate0453,z⟩
  have hy (l : Q'⊕T) : LinearIndependent k (secondarySecond0245 Dj s₀ v vc l) := by
    cases l with
    | inr t => exact isEmptyElim t
    | inl q =>
      have hRec :
          (fun o : Option U => o.elim
            ((P.comp F) (ownerCoordinate0453 (.inr (.inl q))))
            (fun j => (P.comp F) (ownerWave0453 (Q:=Q') (S:=T) (fun l => s (.inl l)) s₀ (v j)))) =
          secondarySecond0245 Dj s₀ v vc (.inl q) := by
        funext o i
        cases o with
        | none => rfl
        | some j =>
          exact secondary_wave_read_original0453 (P.comp F) Dj (fun _ => rfl) s₀ (v j) i
      rw [← hRec]
      exact hPhy q
  have hNext : (Ui.mkQ.comp F).ker = Wj := by
    ext x
    change (Submodule.Quotient.mk (F x) : H ⧸ Ui) = 0 ↔ x ∈ Wj
    rw [Submodule.Quotient.mk_eq_zero Ui]
    constructor
    · intro hx
      have hx' : F x ∈ Ui ⊓ F.range := ⟨hx,⟨x,rfl⟩⟩
      rw [hInt] at hx'
      obtain ⟨y,hy,hxy⟩ := hx'
      exact (hF hxy) ▸ hy
    · intro hx
      have hx' : F x ∈ Wj.map F := ⟨x,hx,rfl⟩
      rw [←hInt] at hx'
      exact hx'.1
  have hOut : (P.ker.mkQ.comp F).ker = (P.comp F).ker := by
    ext x
    change P.ker.mkQ (F x) = 0 ↔ P (F x) = 0
    exact Submodule.Quotient.mk_eq_zero P.ker
  exact ⟨F,hF,hY,hInt,hNext,hOut,hW,hW₀,
    literal_H0_rank_of_physical_stripes_0245 Di ⟨s,d,(P.comp F) ∘ ownerCoordinate0453,z⟩
      w wp s₀ v vc cut hz hy hkill hLead⟩

#print axioms x2_plain_starless_geometric_H02253
end RectangularH3.X2
