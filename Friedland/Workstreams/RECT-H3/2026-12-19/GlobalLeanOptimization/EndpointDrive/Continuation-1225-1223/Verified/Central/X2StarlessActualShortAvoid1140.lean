import X2StarlessGeometricH02253
import X2ActualShortPrimaryAvoid1140

namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
open scoped BigOperators

universe u
variable {k B Qi Ti C Qj Tj I J H : Type*} {U UC : Type u}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj] [IsEmpty Tj]
  [Fintype U] [Fintype UC] [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "Fi" => B ⊕ (Qi ⊕ Ti)
local notation "Fj" => C ⊕ (Qj ⊕ Tj)
local notation "Ej" => (Fj → k)

/-- Short (78), starless secondary owner: the primary also retains its
actual (77) incoming and outgoing preimages. The secondary is realized
over the same original Ui and P, using the very third directions which
were removed for primary independence. -/
theorem x2_starless_actual_short_avoid1140
    (d r m dNext dOut : ℕ) (hr : r≤d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card Fi) (hSmall : d-r≤m)
    (sl : Fi→k) (sᵢ₀ sᵢ₁ : k) (hs : Function.Injective sl)
    (h₀ : ∀ l : B,sl (.inl l)≠sᵢ₀) (ha : sᵢ₀≠sᵢ₁)
    (routine : Qi→J→k) (basicSecondary : C→J→k)
    (Ui : Submodule k H) (P : H→ₗ[k](I→k))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank k Ui=finrank k (Fi→k))
    (hK : 1+d≤finrank k (I→k))
    (hShort : Fintype.card B+Fintype.card Ti+Fintype.card (Qj⊕Tj)≤Fintype.card J)
    (hW : d≤dNext) (hN : m≤dOut)
    (hNext : finrank k Ui+(dNext-d)≤finrank k H)
    (hOut : finrank k Ui+(dOut-m)≤finrank k H)
    (need : Prop) (hPos : need→d-r<m) (hRankN : m≤finrank k (I→k))
    (sj dj : Fj→k) (sj₀ : k) (v : U→C→k) (vc : UC→C→k)
    (hv : LinearIndependent k v) (hsep : ∀ c : C,sj (.inl c)≠sj₀)
    (hRoom : Fintype.card U+1≤finrank k (I→k)) (hKj : finrank k (I→k)≤finrank k Ej) :
    let liftj : (C→k) → Ej := fun f => Sum.elim f (fun _ => 0)
    let Wj := span k (Set.range (liftj ∘ v))
    let Dj₀ := coordinateDiagonal (slopeDiagonal0113 sj sj₀)
    finrank k (Ej ⧸ Wj)=finrank k (H ⧸ Ui) →
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B)
      (Del : Submodule k (J→k)) (z' : C⊕(Qj⊕Tj)→J→k)
      (Di : LiteralDonor0134 k B (Qi⊕Ti) I J) (Ψ : (Fi→k) ≃ₗ[k] Ui)
      (Next Out : Submodule k H) (N : Submodule k (Fi→k)) (Jj : Ej→ₗ[k] H),
      let w := massStripeW1352 (k:=k) a b
      let wp := fun t : Fin (d-r) => w (.inl t)
      let lift := nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti)
      let W := span k (Set.range (lift ∘ w))
      let WP := span k (Set.range (lift ∘ wp))
      let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₀))
      let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₁))
      let S := WP.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₁))
      let Jp := Ui.subtype.comp Ψ.toLinearMap
      let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,dj,(P.comp Jj)∘ownerCoordinate0453,z'⟩
      (∀ t,b t∉Set.range a) ∧ finrank k W=d ∧ finrank k N=m ∧
      S≤N ∧ Disjoint N W ∧ N⊓W₀=⊥ ∧ N⊓Wstar=S ∧
      (need→∃ x∈N,P (Jp x)≠0) ∧ Disjoint N (P.comp Jp).ker ∧
      finrank k Next=dNext ∧ finrank k Out=dOut ∧
      Next ⊓ Ui=W.map Jp ∧ Out ⊓ Ui=N.map Jp ∧
      (Next.mkQ.comp Jp).ker=W ∧ (Out.mkQ.comp Jp).ker=N ∧
      Del=span k (Set.range (z'∘Sum.inr)) ∧
      LinearIndependent k (z'∘Sum.inr) ∧
      (∀ u : Qj⊕Tj,Del.mkQ (z' (.inr u))=0) ∧
      (∀ c : C,z' (.inl c)=basicSecondary c) ∧
      Di.y=(P.comp Jp)∘literalCoordinate0330 ∧ Di.slope=sl ∧ Di.speed=sl ∧
      (∀ q : Qi,Di.z (.inr (.inl q))=routine q) ∧
      Function.Injective Jj ∧ Function.Surjective (P.comp Jj) ∧
      (Ui.mkQ.comp Jj).ker=Wj ∧ (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker ∧
      Disjoint (P.comp Jj).ker Wj ∧ Disjoint (P.comp Jj).ker (Wj.map Dj₀) ∧
      finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w wp sj₀ v vc))) =
        Fintype.card (PrimaryMark0134 B Ti (Fin (d-r)⊕Fin r) (Fin (d-r)))+
          Fintype.card (SecondaryMark0134 Qj Tj U UC) := by
  intro liftj Wj Dj₀ hDim
  obtain ⟨a,b,Del,z',Di,Ψ,Next,Out,N,
    hb,hd,hm,hSN,hNW,hN0,hNs,hnz,hSep,hnd,hod,hnI,hoI,hnK,hoK,
    hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hLead⟩ :=
    actual_short_primary_avoid_1140 (U:=Qj⊕Tj)
      d r m dNext dOut hr hbudget hgt hCap hSmall sl sᵢ₀ sᵢ₁ hs h₀ ha
      routine basicSecondary Ui P hP hUi hK hShort hW hN hNext hOut need hPos hRankN
  let w := massStripeW1352 (k:=k) a b
  let wp := fun t : Fin (d-r) => w (.inl t)
  obtain ⟨Jj,hJ,hY,_,hJNext,hJOut,hJW,hJW₀,hH₀⟩ :=
    x2_plain_starless_geometric_H02253 Di w wp Ui P sj dj z' sj₀ v vc
      hv hsep hP hRoom hKj Del.mkQ hz hkill hLead hDim
  exact ⟨a,b,Del,z',Di,Ψ,Next,Out,N,Jj,
    hb,hd,hm,hSN,hNW,hN0,hNs,hnz,hSep,hnd,hod,hnI,hoI,hnK,hoK,
    hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hJ,hY,hJNext,hJOut,hJW,hJW₀,hH₀⟩

#print axioms x2_starless_actual_short_avoid1140
end RectangularH3.X2
