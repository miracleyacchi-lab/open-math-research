import X2ConstrainedEligibleProfile2113
import X2CotypeNativeGuard1444
import X2CotypeNativeOrigin1444

namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.X1 RectangularH3.Contact

variable {K G I₀ J₀ I J Ω L : Type*} [Field K] [Infinite K]
variable [Fintype G] [DecidableEq G] [Fintype L]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ V : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]
variable [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype J]
variable [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [DecidableEq (rawBasic0134 (B:=B))]

local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))

/-- Use the actual cofactor chart, its proven eligible relabel action, and
concrete absolute rank witnesses. Intersect *all* witness opens with the
same native guard and count-covariance condition. The normalized Hall
rank bounds then hold jointly at one original raw point. -/
theorem x2_cotype_hall_rank_envelope2113
    (star : ∀u,Q u ⊕ T u) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (Pnext : (Ω → K) → ∀u,(I₀ → K) →ₗ[K] (V u → K))
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (roster : Finset (rawBasic0134 (B:=B)))
    (s : L → Finset (rawBasic0134 (B:=B))) :
    let N := fun x u => (Next u).map (eval x)
    let O := fun x u => (Out u).map (eval x)
    let M := fun x u => (Own u).map (eval x)
    let Guard : (Raw → K) → Prop := cotypeNativeGuard1444 star e N O M g p SY SZ Pnext
    let origin := x2CotypeNativeOrigin1444 (WC:=WC) (J₀:=J₀) star e Next Out Own
    let Read (t : Raw → K) := fun l => eval t (origin l)
    let P (s₀ : Finset (rawBasic0134 (B:=B))) :=
      (nativeProfileMatrix0245 g p i j SY SZ s₀).map (bind₁ origin)
    let h0 := Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T)
      (W:=W) (WP:=WP) (WC:=WC) i j)
    Generic Guard →
    (∃ t, h0 ≤ ((P ∅).map (eval t)).rank) →
    (∀ l, ∃ t, Fintype.card I * Fintype.card J ≤ ((P (s l)).map (eval t)).rank) →
    ∃ f : (G→ℕ)→ℕ, Generic (fun t =>
      ∃ _ht : Guard t, ∃ hp : NativePivotGuard0203 (decodeNative0203 (Read t)) g p SY SZ,
        (normalizedFullFree0203 (decodeNative0203 (Read t)) g p i j SY SZ hp ∅).rank = h0 ∧
        (∀ l, (normalizedFullFree0203 (decodeNative0203 (Read t))
          g p i j SY SZ hp (s l)).rank = Fintype.card I * Fintype.card J) ∧
        ∀ s₀, s₀ ⊆ roster → literalAugProfile0245
          (normalizedPhysicalRow0203 (decodeNative0203 (Read t)) g p SY SZ hp) i j s₀ =
          f (ownerCounts0113 Sigma.fst s₀)) := by
  classical
  intro N O M Guard origin Read P h0 hG hRank hAug
  have hRead (t : Raw → K) : Read t = x2CotypeNativeChart1444 star e N O M t :=
    x2_cotype_native_origin_read1444 star e Next Out Own t
  have hPhys (t : Raw → K) (ht : Guard t) :
      NativePivotGuard0203 (decodeNative0203 (Read t)) g p SY SZ := by
    rw [hRead t]
    exact ht.2.2.1
  have hInv (t : Raw → K) (ht : Guard t) (π : ∀u,Equiv.Perm (B u))
      (_ : ∀ u b,(⟨u,b⟩ : rawBasic0134 (B:=B))∉roster → π u b=b) :
      ∃ t', Guard t' ∧ Read t' = Read t ∘ (nativeCoordPerm0203 π).symm := by
    obtain ⟨t',_,ht',hEq⟩ := x2_cotype_native_hInv1444 star e N O M g p SY SZ Pnext t ht π
    rw [← hRead t,← hRead t'] at hEq
    exact ⟨t',ht',hEq⟩
  obtain ⟨f,hCnt⟩ := native_constrained_eligible_profile2113 origin g p i j SY SZ Guard hG roster hInv hPhys
  have hEval (t : Raw → K) (ht : Guard t) (s₀ : Finset (rawBasic0134 (B:=B))) :
      ((P s₀).map (eval t)).rank =
        (normalizedFullFree0203 (decodeNative0203 (Read t)) g p i j SY SZ (hPhys t ht) s₀).rank := by
    have he : (P s₀).map (eval t) =
        (nativeProfileMatrix0245 g p i j SY SZ s₀).map (eval (Read t)) := by
      ext r c
      exact eval₂Hom_bind₁ (RingHom.id K) t origin (nativeProfileMatrix0245 g p i j SY SZ s₀ r c)
    rw [he]
    exact native_profile_rank_read0245 _ g p i j SY SZ (hPhys t ht)
      ((native_y_det_iff0245 _ g SY).mpr (hPhys t ht).yTop)
      ((native_z_det_iff0245 _ g p SZ).mpr (hPhys t ht).zTop) s₀
  obtain ⟨t₀,h₀⟩ := hRank
  have hg₀ := (generic_rank_at_least_witness_0113 (P ∅) t₀).mono
    (fun _ h => h₀.trans h)
  have hgAll (l : L) : Generic (fun t => Fintype.card I * Fintype.card J ≤ ((P (s l)).map (eval t)).rank) := by
    obtain ⟨tₗ,hₗ⟩ := hAug l
    exact (generic_rank_at_least_witness_0113 (P (s l)) tₗ).mono (fun _ h => hₗ.trans h)
  refine ⟨f,((hCnt.and hg₀).and (generic_forall hgAll)).mono ?_⟩
  rintro t ⟨⟨⟨ht,hct⟩,hlo⟩,hall⟩
  let hp := hPhys t ht
  refine ⟨ht,hp,?_,fun l => ?_,hct⟩
  · rw [hEval t ht ∅] at hlo
    apply Nat.le_antisymm _ hlo
    have hr := Matrix.rank_le_card_width (normalizedFullFree0203 (decodeNative0203 (Read t)) g p i j SY SZ hp ∅)
    simpa only [h0,AllAugMarks0203,coreMark0134,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Finset.card_empty,zero_mul,add_zero] using hr
  · have hl := hall l
    rw [hEval t ht (s l)] at hl
    apply Nat.le_antisymm _ hl
    exact le_trans (Matrix.rank_le_card_height _) (by rw [Fintype.card_prod])

#print axioms x2_cotype_hall_rank_envelope2113
end RectangularH3.X2
