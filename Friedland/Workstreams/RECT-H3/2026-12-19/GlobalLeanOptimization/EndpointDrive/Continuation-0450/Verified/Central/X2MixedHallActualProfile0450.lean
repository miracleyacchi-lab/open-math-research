import X2ConstrainedEligibleProfile2113
import X2MixedNativeHInv0338
import X2MixedSelectedProjection0411
import X2MixedSameRawRank0411
import X2OrdinaryFullFree0245
import X2SelectedBasicRoster0411
namespace RectangularH3.X2
open Matrix MvPolynomial Module RectangularH3.X1 RectangularH3.Contact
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

/-- Use actual determinant factors of the selected owner frames,
instead of assuming the augmented free-column rank. The original
H0 rank witness, mixed guard and all selected second frames coexist
in one raw parameter point with the owner-count profile. Thus every
chosen actual K-set saturates the same normalized H0, as required
by the all-subsets Rado consumer. -/
theorem x2_mixed_hall_actual_profile0450
    (next out : G→G) (star : ∀u,Option (Q u⊕T u))
    (e : ∀u,F u≃A u⊕(D u⊕OC u)⊕EC u)
    (hc : ∀u,Fintype.card (F u)=m u)
    (g p i j : G) (SY : YTopSplit0203 ℂ B Q T g (Fin b) I)
    (SZ : ZTopSplit0203 ℂ B Q T g p J₀ J)
    (roster : Finset (rawBasic0134 (B:=B)))
    (owner : L→G) (pick : ∀l,S↪B (owner l)) (ρ : Fin b≃Fin (m g)⊕S)
    (hPick : ∀ l h,(⟨owner l,pick l h⟩ : rawBasic0134 (B:=B)) ∈ roster) :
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
    ∃ f : (G→ℕ)→ℕ, Generic (fun t =>
      ∃ hp : NativePivotGuard0203 (Rec t) g p SY SZ,
        Guard t ∧ (∀u,Function.Injective (cotypeOwnerEval1352 (t ∘ Sum.inl) u).mulVec) ∧
        (∀u,U t u⊔U t (next u)=⊤) ∧ (∀u,U t u⊔U t (out u)=⊤) ∧
        (∀u,Disjoint (U t u⊓U t (next u)) (U t u⊓U t (out u))) ∧
        (normalizedFullFree0203 (Rec t) g p i j SY SZ hp ∅).rank=h0 ∧
        (∀ s,s⊆roster → literalAugProfile0245 (normalizedPhysicalRow0203 (Rec t) g p SY SZ hp) i j s =
          f (ownerCounts0113 Sigma.fst s)) ∧
        (∀ s,s⊆roster → (∀ h∈s,h.1=j) → s.card=jRoster.card →
          s.card≤literalAugProfile0245 (normalizedPhysicalRow0203 (Rec t) g p SY SZ hp) i j s) ∧
        ∀ l,∃ s : Finset (rawBasic0134 (B:=B)),s⊆roster ∧
          (∀ h∈s,h.1=owner l) ∧ s.card=Fintype.card S ∧
          Function.Surjective (Fintype.linearCombination ℂ
            (fun l : s => (normalizedPhysicalRow0203 (Rec t) g p SY SZ hp).freeBasicY l))) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro O N D' NB OB MB Pnext Guard orig Read Rec Y Ug h0 P0 jRoster Pj U hG hAmb hRank hJRank hDet
  have hRead (t : Raw[next,out]→ℂ) : Read t=x2CotypeMixedNativeChart2253 star e NB OB MB t :=
    x2_cotype_mixed_native_origin_read2253 star e N D' O t
  have hPhys (t : Raw[next,out]→ℂ) (ht : Guard t) :
      NativePivotGuard0203 (decodeNative0203 (Read t)) g p SY SZ := by
    rw [hRead t]
    exact ht.2.2.1
  have hInv (t : Raw[next,out]→ℂ) (ht : Guard t) (π : ∀u,Equiv.Perm (B u))
      (_ : ∀u b,(⟨u,b⟩ : rawBasic0134 (B:=B))∉roster→π u b=b) :
      ∃t',Guard t' ∧ Read t'=Read t ∘ (nativeCoordPerm0203 π).symm := by
    obtain ⟨t',_,ht',hEq⟩ := x2_mixed_native_hInv0338 star e NB OB MB g p SY SZ Pnext t ht π
    rw [←hRead t,←hRead t'] at hEq
    exact ⟨t',ht',hEq⟩
  obtain ⟨f,hCnt⟩ := native_constrained_eligible_profile2113 orig g p i j SY SZ Guard hG roster hInv hPhys
  obtain ⟨t₀,h₀⟩ := hRank
  have hg₀ := (generic_rank_at_least_witness_0113 P0 t₀).mono (fun _ h=>h₀.trans h)
  obtain ⟨tj,hj⟩ := hJRank
  have hgj := (generic_rank_at_least_witness_0113 Pj tj).mono (fun _ h=>hj.trans h)
  refine ⟨f,((((hCnt.and hg₀).and hgj).and hAmb).and (generic_forall hDet)).mono ?_⟩
  rintro t ⟨⟨⟨⟨⟨ht,hct⟩,hlo⟩,hlj⟩,hI,hN,hO,hDis⟩,hdet⟩
  let hp : NativePivotGuard0203 (Rec t) g p SY SZ := ht.2.2.1
  let R := normalizedPhysicalRow0203 (Rec t) g p SY SZ hp
  have hEval (s : Finset (rawBasic0134 (B:=B))) :
      (((nativeProfileMatrix0245 g p i j SY SZ s).map (bind₁ orig)).map (eval t)).rank =
        (normalizedFullFree0203 (Rec t) g p i j SY SZ hp s).rank := by
    exact x2_mixed_same_raw_rank0411 star e N D' O t g p i j s SY SZ
      (actualNormalizedQuot0203 SY (nativeYMarked0203 (Rec t) g) hp.yTop)
      (actual_normalized_quot_onto0203 _ _ _) (actual_normalized_quot_ker0203 _ _ _) hp
  have hCore : (normalizedFullFree0203 (Rec t) g p i j SY SZ hp ∅).rank=h0 := by
    change h0≤(((nativeProfileMatrix0245 g p i j SY SZ ∅).map (bind₁ orig)).map (eval t)).rank at hlo
    rw [hEval ∅] at hlo
    apply Nat.le_antisymm _ hlo
    have hr:=Matrix.rank_le_card_width (normalizedFullFree0203 (Rec t) g p i j SY SZ hp ∅)
    simpa only [h0,AllAugMarks0203,coreMark0134,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Finset.card_empty,zero_mul,add_zero] using hr
  refine ⟨hp,ht,hI,hN,hO,hDis,hCore,?_,?_,?_⟩
  · have align (A₁ A₂ : X2RawReceiver0134 ℂ G (Fin b) J₀ B Q T A D C) (he : A₁=A₂)
        (h₁ : NativePivotGuard0203 A₁ g p SY SZ) (h₂ : NativePivotGuard0203 A₂ g p SY SZ) :
        normalizedPhysicalRow0203 A₁ g p SY SZ h₁ = normalizedPhysicalRow0203 A₂ g p SY SZ h₂ := by
      subst A₂
      rfl
    rw [align _ _ (congrArg decodeNative0203 (hRead t)) _ hp] at hct
    exact hct
  · intro s hs hOwn hcard
    have hSub : s⊆jRoster := fun l hl=>Finset.mem_filter.mpr ⟨hs hl,hOwn l hl⟩
    have hEq : s=jRoster := Finset.eq_of_subset_of_card_le hSub hcard.ge
    subst s
    change h0+jRoster.card≤(((nativeProfileMatrix0245 g p i j SY SZ jRoster).map (bind₁ orig)).map (eval t)).rank at hlj
    rw [hEval jRoster] at hlj
    change jRoster.card ≤ (normalizedFullFree0203 (Rec t) g p i j SY SZ hp jRoster).rank-
      (normalizedFullFree0203 (Rec t) g p i j SY SZ hp ∅).rank
    omega
  · intro l
    have hT : Function.Surjective (Fintype.linearCombination ℂ (fun h : S =>
      (R.donor (owner l)).y (.inl (pick l h)))) := by
      exact x2_mixed_selected_projection0411 next out star e hc g p (owner l) SY SZ (pick l) ρ t
        hI (hN g) (hO g) hp (hdet l)
    obtain ⟨s,hs,hOwn,hCard,hY⟩ := x2_selected_basic_roster0411 R (owner l) (pick l) roster (hPick l) hT
    exact ⟨s,hs,hOwn,hCard,hY⟩
#print axioms x2_mixed_hall_actual_profile0450
end RectangularH3.X2
