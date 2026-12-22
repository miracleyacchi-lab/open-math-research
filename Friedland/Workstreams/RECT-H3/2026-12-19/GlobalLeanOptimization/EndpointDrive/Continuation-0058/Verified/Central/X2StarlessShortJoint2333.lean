import X2StarlessGeometricH02253
import X2ShortOnOriginalOwner0857

namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
open scoped BigOperators

universe u
variable {k B Qi Ti C Qj Tj I J H W WP : Type*} {U UC : Type u}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti] [Fintype C]
  [Fintype Qj] [Fintype Tj] [IsEmpty Tj] [Fintype W] [Fintype WP]
  [Fintype U] [Fintype UC] [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "Fi" => B ⊕ (Qi ⊕ Ti)
local notation "Fj" => C ⊕ (Qj ⊕ Tj)
local notation "Ej" => (Fj → k)

/-- One genuine short (78) configuration when j has no star. The
primary short construction chooses its deleted third basis with the
literal j extra index, then the secondary frame uses exactly those
vectors. The same fixed physical Ui and projection P occur in both. -/
theorem x2_starless_short_joint2333
    (Ui : Submodule k H) (P : H →ₗ[k] (I→k))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank k Ui = finrank k (Fi→k))
    (sᵢ : Fi→k) (hsi : Function.Injective sᵢ)
    (routine : Qi→J→k) (basicSecondary : C→J→k)
    (w : W→B→k) (e : WP↪W)
    (hw : LinearIndependent k w) (hm : ∀ u,∑ l, w u l=0)
    (hKi : 1+Fintype.card W≤finrank k (I→k))
    (hShort : Fintype.card B+Fintype.card Ti+Fintype.card (Qj⊕Tj)≤Fintype.card J)
    (sj dj : Fj→k) (s₀ : k) (v : U→C→k) (vc : UC→C→k)
    (hv : LinearIndependent k v) (hsep : ∀ l : C,sj (.inl l)≠s₀)
    (hRoom : Fintype.card U+1≤finrank k (I→k)) (hKj : finrank k (I→k)≤finrank k Ej) :
    let lift : (C→k) → Ej := fun f => Sum.elim f (fun _ => 0)
    let Wj := span k (Set.range (lift ∘ v))
    let D₀ := coordinateDiagonal (slopeDiagonal0113 sj s₀)
    finrank k (Ej ⧸ Wj)=finrank k (H ⧸ Ui) →
    ∃ (Del : Submodule k (J→k)) (z' : C ⊕ (Qj⊕Tj)→J→k)
      (Di : LiteralDonor0134 k B (Qi⊕Ti) I J) (Ψi : (Fi→k) ≃ₗ[k] Ui)
      (Jj : Ej →ₗ[k] H),
      Del=span k (Set.range (z'∘Sum.inr)) ∧
      LinearIndependent k (z'∘Sum.inr) ∧
      (∀ u : Qj⊕Tj, Del.mkQ (z' (.inr u))=0) ∧
      (∀ c : C,z' (.inl c)=basicSecondary c) ∧
      Di.y=(P.comp (Ui.subtype.comp Ψi.toLinearMap)) ∘ literalCoordinate0330 ∧
      Di.slope=sᵢ ∧ Di.speed=sᵢ ∧
      (∀ q : Qi,Di.z (.inr (.inl q))=routine q) ∧
      Function.Injective Jj ∧ Function.Surjective (P.comp Jj) ∧
      (Ui.mkQ.comp Jj).ker=Wj ∧ (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker ∧
      Disjoint (P.comp Jj).ker Wj ∧ Disjoint (P.comp Jj).ker (Wj.map D₀) ∧
      (let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J :=
        ⟨sj,dj,(P.comp Jj)∘ownerCoordinate0453,z'⟩
      finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w (w∘e) s₀ v vc))) =
        Fintype.card (PrimaryMark0134 B Ti W WP)+Fintype.card (SecondaryMark0134 Qj Tj U UC)) := by
  intro lift Wj D₀ hDim
  obtain ⟨Del,z',Di,Ψi,hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hLead⟩ :=
    short_on_original_owner0857 (U:=Qj⊕Tj)
      sᵢ routine basicSecondary w e Ui P hP hUi hsi hw hm hKi hShort
  obtain ⟨Jj,hJ,hY,_,hNext,hOut,hW,hW₀,hH₀⟩ :=
    x2_plain_starless_geometric_H02253 Di w (w∘e) Ui P sj dj z' s₀ v vc
      hv hsep hP hRoom hKj Del.mkQ hz hkill hLead hDim
  exact ⟨Del,z',Di,Ψi,Jj,hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hJ,hY,hNext,hOut,hW,hW₀,hH₀⟩

#print axioms x2_starless_short_joint2333
end RectangularH3.X2
