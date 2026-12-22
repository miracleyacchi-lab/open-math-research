import X2MixedHallActualProfile0450
import X2HallEnvelopeOneOrd1300
import X2MixedInstallBasicRaw0450
namespace RectangularH3.X2
open Matrix MvPolynomial Module
open scoped BigOperators
open RectangularH3.X1 RectangularH3.Contact
variable {G J₀ I J S L : Type} [Fintype G] [DecidableEq G] [Fintype J₀] [Fintype I] [Fintype J]
variable [Fintype S] [DecidableEq S] [Fintype L]
variable {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)] [∀u,Fintype (D u)] [∀u,Fintype (C u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))
local notation "Raw[" n "," o "]" => (Ω ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀
      (A u) (D u) (OC u) (EC u) (C u) UType[u,n u] UType[u,o u] (Fin (m u))))

/-- Consume the actual common raw rank and selected-column witnesses,
not an assumed all-Hall function. This is the genuine maximal basic bank; it may be strictly smaller than the quotient.
No full basic-only capacity assumption is needed. -/
theorem x2_mixed_maximal_basic_actual0534
    (next out : G→G) (star : ∀u,Option (Q u⊕T u))
    (e : ∀u,F u≃A u⊕(D u⊕OC u)⊕EC u)
    (hc : ∀u,Fintype.card (F u)=m u)
    (g p i j : G) (SY : YTopSplit0203 ℂ B Q T g (Fin b) I)
    (SZ : ZTopSplit0203 ℂ B Q T g p J₀ J)
    (roster : Finset (rawBasic0134 (B:=B)))
    (owner : L→G) (pick : ∀l,S↪B (owner l)) (ρ : Fin b≃Fin (m g)⊕S)
    (hPick : ∀ l h,(⟨owner l,pick l h⟩ : rawBasic0134 (B:=B)) ∈ roster)
    (active : G→Bool)
    (hActive : ∀ u,active u=true → ∃ l,owner l=u)
    (hExcluded : ∀ u,u≠j → active u=false → ownerCounts0113 Sigma.fst roster u=0)
    (hg : ∀ l∈roster,l.1≠g) (hp₀ : ∀ l∈roster,l.1≠p) (hi : ∀ l∈roster,l.1≠i) :
    let O := fun u=>cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let N := fun u=>cotypeUniversalIntersection1352 (O u) (O (next u))
    let D' := fun u=>cotypeUniversalIntersection1352 (O u) (O (out u))
    let NB := fun (x : Ω→ℂ) u => (N u).map (eval x)
    let OB := fun (x : Ω→ℂ) u => (D' u).map (eval x)
    let MB := fun (x : Ω→ℂ) u => (O u).map (eval x)
    let Pnext := fun (x : Ω→ℂ) u=>cotypeNeighborQuot1702 x (next u)
    let Guard := x2MixedNativeGuard0338 (WC:=C) star e NB OB MB g p SY SZ Pnext
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=C) (J₀:=J₀) star e N D' O
    let _Read := fun t : Raw[next,out]→ℂ => fun l=>eval t (orig l)
    let Rec := fun t : Raw[next,out]→ℂ=>decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    let Y (l : L) : Matrix (Fin b) S (MvPolynomial (Raw[next,out]) ℂ) := fun i h=>orig (.y (owner l) (.inl (pick l h)) i)
    let Ug := (O g).map (rename Sum.inl)
    let h0 := Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=A) (WP:=D) (WC:=C) i j)
    let P0 := (nativeProfileMatrix0245 g p i j SY SZ ∅).map (bind₁ orig)
    let jRoster := roster.filter (fun h=>h.1=j)
    let Pj := (nativeProfileMatrix0245 g p i j SY SZ jRoster).map (bind₁ orig)
    let U (t : Raw[next,out]→ℂ) u := (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVecLin.range
    Generic Guard →
    Generic (fun t : Raw[next,out]→ℂ =>
      (∀u,Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
      (∀u,U t u⊔U t (next u)=⊤) ∧
      (∀u,U t u⊔U t (out u)=⊤) ∧
      (∀u,Disjoint (U t u⊓U t (next u)) (U t u⊓U t (out u)))) →
    (∃ t,h0 ≤ (P0.map (eval t)).rank) →
    (∃ t,h0+jRoster.card ≤ (Pj.map (eval t)).rank) →
    (∀ l,Generic (fun t => eval t (((Matrix.fromCols Ug (Y l)).submatrix ρ.symm _root_.id).det)≠0)) →
    (∑ u : G,if active u then Fintype.card S else ownerCounts0113 Sigma.fst roster u) ≤
      Fintype.card I * Fintype.card J-h0 →
    ∃ t : Raw[next,out]→ℂ, ∃ hp : NativePivotGuard0203 (Rec t) g p SY SZ,
      Guard t ∧ (∀u,Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
      (∀u,U t u⊔U t (next u)=⊤) ∧ (∀u,U t u⊔U t (out u)=⊤) ∧
      (∀u,Disjoint (U t u⊓U t (next u)) (U t u⊓U t (out u))) ∧
      let R := normalizedPhysicalRow0203 (Rec t) g p SY SZ hp
      let H0 := Submodule.span ℂ (Set.range (R.core i j))
      ∃ s : Finset (rawBasic0134 (B:=B)), s⊆roster ∧
        s.card=min (finrank ℂ ((I×J→ℂ) ⧸ H0)) roster.card ∧
        ∃ t' : Raw[next,out]→ℂ,
        ∃ hp' : NativePivotGuard0203 (Rec t') g p SY SZ,
        let R' := normalizedPhysicalRow0203 (Rec t') g p SY SZ hp'
        t' ∘ Sum.inl=t ∘ Sum.inl ∧
        R'.core i j=R.core i j ∧
        (∀u,((Rec t').donor u).y=((Rec t).donor u).y) ∧
        (∀u,((Rec t').donor u).slope=((Rec t).donor u).slope) ∧
        (Rec t').w=(Rec t).w ∧ (Rec t').wp=(Rec t).wp ∧
        (Rec t').wc=(Rec t).wc ∧ (Rec t').anchor=(Rec t).anchor ∧
        LinearIndependent ℂ (H0.mkQ ∘ fun l : s=>ordinary0134 (R'.donor l.val.1) (.inl l.val.2)) ∧
        finrank ℂ (Submodule.span ℂ (Set.range (H0.mkQ ∘
          fun l : s=>ordinary0134 (R'.donor l.val.1) (.inl l.val.2)))) =
          min (finrank ℂ ((I×J→ℂ) ⧸ H0)) roster.card := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro O N D' NB OB MB Pnext Guard orig Read Rec Y Ug h0 P0 jRoster Pj U hG hAmb hRank hJRank hDet hBudget
  obtain ⟨f,hP⟩ := x2_mixed_hall_actual_profile0450 next out star e hc g p i j SY SZ roster owner pick ρ hPick
    hG hAmb hRank hJRank hDet
  obtain ⟨t,hp,ht,hI,hN,hO,hDis,hCore,hProf,hEx,hOrd⟩ := hP.nonempty
  let R := normalizedPhysicalRow0203 (Rec t) g p SY SZ hp
  let H0 := Submodule.span ℂ (Set.range (R.core i j))
  have hR : finrank ℂ H0=h0 := by
    have he := augmented_freeThird_rank_readback0134 (R.core i j) R.freeBasicY (∅ : Finset (rawBasic0134 (B:=B)))
    change (normalizedFullFree0203 (Rec t) g p i j SY SZ hp ∅).rank =
      finrank ℂ H0+finrank ℂ (⊥ : Submodule ℂ ((I×J→ℂ) ⧸ H0)) at he
    rw [finrank_bot,add_zero,hCore] at he
    exact he.symm
  have hδ : finrank ℂ ((I×J→ℂ) ⧸ H0)=Fintype.card I*Fintype.card J-h0 := by
    have h := H0.finrank_quotient_add_finrank
    rw [hR,Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at h
    omega
  let cap := ownerCounts0113 Sigma.fst roster
  have hOrd' (u : G) (hu : active u=true) : ∃ s : Finset (rawBasic0134 (B:=B)),
      s⊆roster ∧ (∀ l∈s,l.1=u) ∧ s.card=Fintype.card S ∧
        Function.Surjective (Fintype.linearCombination ℂ (fun l : s=>R.freeBasicY l)) := by
    obtain ⟨l,rfl⟩ := hActive u hu
    exact hOrd l
  have hEnv (x : G→ℕ) (hx : ∀u,x u≤cap u) :
      min (finrank ℂ ((I×J→ℂ) ⧸ H0) : ℤ) (∑u:G,(x u:ℤ)) ≤ (f x : ℤ) := by
    have hh := literal_X2_envelope_one_minor1300 R i j (Fintype.card S) active f roster
      hExcluded (hδ.symm ▸ hBudget) hProf hOrd' hEx x hx
    exact_mod_cast hh
  obtain ⟨s,hs,hCard⟩ := Finset.exists_subset_card_eq (min_le_right (finrank ℂ ((I×J→ℂ) ⧸ H0)) roster.card)
  have hcδ : s.card≤finrank ℂ ((I×J→ℂ) ⧸ H0) := hCard.le.trans (min_le_left _ _)
  have hCap (u : G) : ownerCounts0113 Sigma.fst s u≤cap u :=
    Finset.card_le_card (Finset.filter_subset_filter _ hs)
  have hProf' (q : Finset (rawBasic0134 (B:=B))) (hq : q⊆s) :
      (finrank ℂ ↑(q.sup (fun l=>((freeThirdColumn0134 (J:=J) (R.freeBasicY l)).range).map H0.mkQ)) : ℤ) =
        (f (ownerCounts0113 Sigma.fst q) : ℤ) := by
    rw [← literal_profile_quotient_read0245 R i j q]
    exact_mod_cast hProf q (hq.trans hs)
  obtain ⟨z,hLin,_⟩ := x2_original_free_third_values0134 H0
    (fun l=>freeThirdColumn0134 (J:=J) (R.freeBasicY l)) Sigma.fst cap
    (fun x=>(f x:ℤ)) s hcδ hCap hProf' hEnv
  obtain ⟨t',ht',hA',hp',hRow⟩ := x2_mixed_install_normalized_basic_on_raw0450 star e NB OB MB t g p
    SY SZ s z (fun l=>hg l (hs l.property)) (fun l=>hp₀ l (hs l.property)) hp
  let R' := normalizedPhysicalRow0203 (Rec t') g p SY SZ hp'
  have hCore' : R'.core i j=R.core i j := by
    change (normalizedPhysicalRow0203 (Rec t') g p SY SZ hp').core i j=_
    rw [hRow]
    exact basic_install_same_core0245 R s z i j (fun l=>hi l (hs l.property))
  have hL : (fun l : s=>ordinary0134 (R'.donor l.val.1) (.inl l.val.2)) =
      fun l : s=>freeThirdColumn0134 (R.freeBasicY l) (z l) := by
    funext l r
    rw [show R'=R.installBasicZ0245 s z from hRow]
    change (R.freeBasicY l r.1) *
      ((R.installBasicZ0245 s z).donor l.val.1).z (.inl l.val.2) r.2 =
      (R.freeBasicY l r.1) * z l r.2
    simp [X2RawReceiver0134.installBasicZ0245,l.property]
  have hActual : Rec t' = (Rec t).installBasicZ0245 s (fun l=>SZ.symm (0,z l)) := hA'
  refine ⟨t,hp,ht,hI,hN,hO,hDis,s,hs,hCard,t',hp',ht',hCore',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u; rw [hActual]; rfl
  · intro u; rw [hActual]; rfl
  · rw [hActual]; rfl
  · rw [hActual]; rfl
  · rw [hActual]; rfl
  · rw [hActual]; rfl
  · rw [hL];exact hLin
  · rw [hL]
    have hm := finrank_span_eq_card hLin
    rwa [Fintype.card_coe,hCard] at hm
#print axioms x2_mixed_maximal_basic_actual0534
end RectangularH3.X2
