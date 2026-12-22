import X2MarkedSecondaryH00338
import X2ActualShortPrimary772113
namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
open scoped BigOperators
variable {k B Qi Ti C Qj Tj I J H : Type*}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj] [Subsingleton Tj]
  [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj]
  [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "Fi" => B ⊕ (Qi ⊕ Ti)
local notation "Fj" => C ⊕ (Qj ⊕ Tj)
local notation "Ej" => (Fj → k)

/-- Same original Ui and receiver P, with both genuine marked mass
banks. The marked j H₀ test has no assumed secondary rank. This is
the physical short branch, prior to native raw chart admission. -/
theorem x2_marked_actual_short0338
    (d r m dNext dOut dj rj : ℕ) (hr : r≤d) (hrj : rj≤dj)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card Fi) (hSmall : d-r≤m)
    (hjBudget : 2*dj-rj≤Fintype.card C) (hjgt : dj<Fintype.card C)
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
    (need : Prop) (hPos : need→d-r<m)
    (sj speedj : Fj→k) (sj₀ : k) (starj : Tj)
    (hsj : Function.Injective sj) (hsep : ∀ c : C,sj (.inl c)≠sj₀)
    (hAj : sj₀≠sj (.inr (.inr starj)))
    (hRoomj : dj+1≤finrank k (I→k)) (hKj : finrank k (I→k)≤finrank k Ej)
    (hSmallj : dj-rj≤finrank k Ej-finrank k (I→k))
    (hDimj : finrank k Ej-dj≤finrank k (H⧸Ui)) :
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B)
      (Del : Submodule k (J→k)) (z' : Fj→J→k)
      (Di : LiteralDonor0134 k B (Qi⊕Ti) I J) (Ψ : (Fi→k) ≃ₗ[k] Ui)
      (Next Out : Submodule k H) (N : Submodule k (Fi→k))
      (a' : (Fin (dj-rj)⊕Fin rj)↪C) (b' : (Fin (dj-rj)⊕Fin rj)→C) (Jj : Ej→ₗ[k] H),
      let w := massStripeW1352 (k:=k) a b
      let wp := fun t : Fin (d-r) => w (.inl t)
      let lift := nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti)
      let W := span k (Set.range (lift ∘ w))
      let WP := span k (Set.range (lift ∘ wp))
      let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₀))
      let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₁))
      let S := WP.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₁))
      let Jp := Ui.subtype.comp Ψ.toLinearMap
      let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,speedj,(P.comp Jj)∘ownerCoordinate0453,z'⟩
      let v := massStripeW1352 (k:=k) a' b'
      let vc := fun t : Fin rj=>v (.inr t)
      let liftj : (C→k)→ₗ[k]Ej :=
        {toFun := fun f=>Sum.elim f (fun _=>0)
         map_add' := fun _ _ => by funext i; cases i <;> simp
         map_smul' := fun _ _ => by funext i; cases i <;> simp}
      let Wj := span k (Set.range (liftj ∘ v))
      let wavej := ownerWave0453 (Q:=Qj) (S:=Tj) (fun l=>sj (.inl l)) sj₀ ∘ v
      let waveSj := ownerWave0453 (Q:=Qj) (S:=Tj) (fun l=>sj (.inl l)) (sj (.inr (.inr starj))) ∘ v
      let W₀j := span k (Set.range wavej)
      let Wsj := span k (Set.range waveSj)
      let Sj := span k (Set.range (waveSj ∘ Sum.inl))
      (∀t,b t∉Set.range a) ∧ finrank k W=d ∧ finrank k N=m ∧
      S≤N ∧ Disjoint N W ∧ N⊓W₀=⊥ ∧ N⊓Wstar=S ∧
      (need→∃ x∈N,P (Jp x)≠0) ∧
      finrank k Next=dNext ∧ finrank k Out=dOut ∧
      Next ⊓ Ui=W.map Jp ∧ Out ⊓ Ui=N.map Jp ∧
      (Next.mkQ.comp Jp).ker=W ∧ (Out.mkQ.comp Jp).ker=N ∧
      Del=span k (Set.range (z'∘Sum.inr)) ∧
      LinearIndependent k (z'∘Sum.inr) ∧
      (∀u : Qj⊕Tj,Del.mkQ (z' (.inr u))=0) ∧
      (∀c : C,z' (.inl c)=basicSecondary c) ∧
      Di.y=(P.comp Jp)∘literalCoordinate0330 ∧ Di.slope=sl ∧ Di.speed=sl ∧
      (∀q : Qi,Di.z (.inr (.inl q))=routine q) ∧
      (∀t,b' t∉Set.range a') ∧ Function.Injective (b' ∘ Sum.inl : Fin (dj-rj)→C) ∧
      Function.Injective Jj ∧ Function.Surjective (P.comp Jj) ∧
      (Ui.mkQ.comp Jj).ker=Wj ∧ (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker ∧
      Disjoint (P.comp Jj).ker Wj ∧ Disjoint (P.comp Jj).ker W₀j ∧
      (P.comp Jj).ker⊓Wsj=Sj ∧
      finrank k (liftj.range.map (P.comp Jj)) =
        min (finrank k (I→k)) (finrank k liftj.range-finrank k Sj) ∧
      finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w wp sj₀ v vc))) =
        Fintype.card (PrimaryMark0134 B Ti (Fin (d-r)⊕Fin r) (Fin (d-r)))+
          Fintype.card (SecondaryMark0134 Qj Tj (Fin (dj-rj)⊕Fin rj) (Fin rj)) := by
  obtain ⟨a,b,Del,z',Di,Ψ,Next,Out,N,
    hb,hd,hm,hSN,hNW,hN0,hNs,hnz,hnd,hod,hnI,hoI,hnK,hoK,
    hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hLead⟩ :=
    actual_short_primary_77_2113 (U:=Qj⊕Tj)
      d r m dNext dOut hr hbudget hgt hCap hSmall sl sᵢ₀ sᵢ₁ hs h₀ ha
      routine basicSecondary Ui P hP hUi hK hShort hW hN hNext hOut need hPos
  let w := massStripeW1352 (k:=k) a b
  let wp := fun t : Fin (d-r)=>w (.inl t)
  obtain ⟨a',b',Jj,hb',hbp',hJ,hY,hQ,hJW,hJW₀,hJWs,hB,hH₀⟩ :=
    x2_plain_marked_geometric_H00338 Di w wp Ui P dj rj hrj hjBudget hjgt
      sj speedj z' sj₀ starj hsj hsep hAj hP hRoomj hKj hSmallj hDimj
      Del.mkQ hz hkill hLead
  have hJOut : (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker := by
    ext x
    change P.ker.mkQ (Jj x)=0 ↔ P (Jj x)=0
    exact Submodule.Quotient.mk_eq_zero P.ker
  exact ⟨a,b,Del,z',Di,Ψ,Next,Out,N,a',b',Jj,hb,hd,hm,hSN,hNW,hN0,hNs,hnz,hnd,hod,
    hnI,hoI,hnK,hoK,hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hb',hbp',hJ,hY,hQ,hJOut,hJW,hJW₀,hJWs,hB,hH₀⟩

#print axioms x2_marked_actual_short0338
end RectangularH3.X2
