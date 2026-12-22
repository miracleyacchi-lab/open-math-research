import X2ActualRetainedMarkedFrames1818
import X2RetainedPhysicalBudget1818
import X2RetainedSameOwnerIncidence1818
import X2InitialOwnerSlopes1818
import X2CotypeFullOutOrbit1444

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators

variable {G J₀ J : Type} [DecidableEq G] [DecidableEq J₀]
variable {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable {b r : ℕ}
local notation "F" => Site0203 B Q T

/-- Construct the actual raw count guard from the original (77)
coefficient-space hypotheses. The source y, complementary frames and
retained x are chosen once. The third columns here seed the guard, not
an independently prescribed local rank witness. -/
theorem x2_guard_payload_of_retained1818
    (next out : G → G) (m : G → ℕ)
    (hmCard : ∀u,Fintype.card (F u)=m u)
    (_hm : ∀u,m u ≤ b)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (ho : ∀u,u ≠ out u) (_hno : ∀u,next u ≠ out u)
    (_hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (site : (Σu,F u) ↪ Fin r) (y₀ : Fin r → Fin b → ℂ)
    (speed : ∀u,F u → ℂ) (z : ∀u,F u → J₀ → ℂ)
    (W WP : ∀u,Submodule ℂ (F u → ℂ))
    (hBasic : ∀ u (x : F u → ℂ),x ∈ W u → ∀ j : Q u ⊕ T u,x (.inr j)=0)
    (_hWP : ∀u,WP u ≤ W u) (star : ∀u,Q u ⊕ T u)
    (g p : G) (hgp : g ≠ p) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J) :
    let s := x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
    let D0 := fun u => markedPhysicalDiagonal1352 (s u) 0
    let Ds := fun u => markedPhysicalDiagonal1352 (s u) (s u (.inr (star u)))
    let o := fun u => m u + m (out u) - b
    (∀u,Disjoint ((WP u).map (Ds u)) (W u)) →
    (∀u,Disjoint ((WP u).map (Ds u)) ((W u).map (D0 u))) →
    (∀u,m u + m (next u) - b = finrank ℂ (W u)) →
    (∀u,finrank ℂ (W u) + o u ≤ m u) →
    (∀u,finrank ℂ ((W u).map (D0 u)) + o u ≤ m u) →
    (∀u,finrank ℂ ((W u).map (Ds u)) + o u ≤ m u) →
    (∀u,finrank ℂ ((WP u).map (Ds u)) ≤ o u) →
    ∀ (x : CotypeCoord1352 G b m → ℂ),
    let U := fun u => LinearMap.range (cotypeOwnerEval1352 x u).mulVecLin
    (∀u,finrank ℂ (U u)=m u) →
    (∀u v,u ≠ v → finrank ℂ (U u ⊓ U v : Submodule ℂ (Fin b → ℂ))=m u + m v - b) →
    (∀u,Disjoint (U u ⊓ U (next u)) (U u ⊓ U (out u))) →
    ∀ (y : Fin r → Fin b → ℂ)
      (F₀ : ∀u,(F u → ℂ) ≃ₗ[ℂ] U u)
      (WC : ∀u,Submodule ℂ (F u → ℂ))
      (comp : ∀u,W u → F (next u) → ℂ),
    (∀pt,pt ∉ Set.range site → y pt = y₀ pt) →
    (∀u,Fintype.linearCombination ℂ (fun l => y (site ⟨u,l⟩)) =
      (U u).subtype.comp (F₀ u).toLinearMap) →
    (∀u (a : W u) i,(∑ j,(a : F u → ℂ) (.inl j) * y (site ⟨u,.inl j⟩) i) +
      (∑ j,comp u a j * y (site ⟨next u,j⟩) i) = 0) →
    (∀u,
      let L := (U u).subtype.comp (F₀ u).toLinearMap
      let Y := (U (out u)).mkQ.comp L
      ((U (next u)).mkQ.comp L).ker = W u ∧
      ((WP u).map (Ds u)).map L ≤ U u ⊓ U (out u) ∧
      finrank ℂ (((W u).map (D0 u)).map Y) = finrank ℂ ((W u).map (D0 u)) ∧
      finrank ℂ (((W u).map (Ds u)).map Y) =
        finrank ℂ ((W u).map (Ds u)) - finrank ℂ ((WP u).map (Ds u)) ∧
      WP u ⊔ WC u = W u ∧ Disjoint (WP u) (WC u) ∧
      Function.Injective ((Y.comp (Ds u)).comp (WC u).subtype)) →
    let A := fun u => Fin (finrank ℂ (W u))
    let D := fun u => Fin (finrank ℂ (WP u))
    let C := fun u => Fin (finrank ℂ (W u) - finrank ℂ (WP u))
    let OC := fun u => Fin (o u - Fintype.card (D u))
    let EC := fun u => Fin (m u - (Fintype.card (A u) + o u))
    ∃ (x : CotypeCoord1352 G b m → ℂ) (y : Fin r → Fin b → ℂ)
      (Rec : X2RawReceiver0134 ℂ G (Fin b) J₀ B Q T A D C)
      (v : ∀u,A u → F (next u) → ℂ)
      (_e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (b-m g)))
      (O : ∀u,Submodule ℂ (F u → ℂ)),
      let Y : ∀u,Matrix (Fin b) (F u) ℂ := fun u i l => (Rec.donor u).y l i
      let U := fun u => LinearMap.range (cotypeOwnerEval1352 x u).mulVecLin
      NativePivotGuard0203 Rec g p SY (cotypeOriginalThirdSplit1702 g p eZ) ∧
      (∀pt,pt ∉ Set.range site → y pt = y₀ pt) ∧
      (∀u l,(Rec.donor u).y l = y (site ⟨u,l⟩)) ∧
      (∀u j i,(∑ l, Rec.w u j l * y (site ⟨u,.inl l⟩) i) +
        (∑ l,v u j l * y (site ⟨next u,l⟩) i) = 0) ∧
      (∀u,Fintype.card (D u) + Fintype.card (OC u) = finrank ℂ (O u)) ∧
      (∀u i,(Rec.donor u).slope (.inl i) ≠ (Rec.donor u).slope (.inr (star u))) ∧
      (∀u,(cotypeNeighborQuot1702 x (next u)).ker = U (next u)) ∧
      (∀u,W u = (Submodule.span ℂ (Set.range (Rec.w u))).map (nativeBasicLift0203 (E:=Q u ⊕ T u))) ∧
      (∀u,U u ⊔ U (next u) = ⊤) ∧
      (∀u,U u ⊔ U (out u) = ⊤) ∧
      (∀u,(Y u).mulVecLin.range ≤ U u) ∧
      (∀u,((U (next u)).mkQ.comp (Y u).mulVecLin).ker = W u) ∧
      (∀u,((U (out u)).mkQ.comp (Y u).mulVecLin).ker = O u) ∧
      (∀u i,(cotypeBasicLift1444 (T:=Q u ⊕ T u) (fun j l => Rec.w u l j)).col i ∈ W u) ∧
      (∀u i,markedPhysicalDiagonal1352 (Rec.donor u).slope ((Rec.donor u).slope (.inr (star u)))
        (nativeBasicLift0203 (E:=Q u ⊕ T u) (Rec.wp u i)) ∈ O u) ∧
      (∀u,LinearIndependent ℂ (cotypeBasicLift1444 (T:=Q u ⊕ T u) (fun j l => Rec.w u l j)).col) ∧
      (∀u,LinearIndependent ℂ (fun i => nativeBasicLift0203 (E:=Q u ⊕ T u) (Rec.wp u i))) ∧
      (∀u,Disjoint (W u) (O u)) ∧
      (∀u j,Rec.wp u j ∈ Submodule.span ℂ (Set.range (Rec.w u))) ∧
      (∀u j,Rec.wc u j ∈ Submodule.span ℂ (Set.range (Rec.w u))) := by
  intro s D0 Ds o _hS _hS0 _hN hWL _h0L _hstarL hmS x U hU hI hDis y F₀ WC comp hy₀ hy hComp h77 A D C OC EC
  obtain ⟨hs,hZero,hstar,_,hDs⟩ := x2_initial_owner_slope_guards1818 (B:=B) star
  let L (u : G) : (F u → ℂ) →ₗ[ℂ] (Fin b → ℂ) := (U u).subtype.comp (F₀ u).toLinearMap
  have hL (u : G) : Function.Injective (L u) := Subtype.val_injective.comp (F₀ u).injective
  have hRan (u : G) : (L u).range = U u := by
    change ((U u).subtype.comp (F₀ u).toLinearMap).range = U u
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  have hFrame (u : G) := x2_actual_retained_marked_frames1818 (W u) (WP u) (WC u)
    (hBasic u) (h77 u).2.2.2.2.1 (h77 u).2.2.2.2.2.1
  choose w wp wc hWLift hPLift hWspan hWPspan hWCspan hwp hWc using hFrame
  let Rec : X2RawReceiver0134 ℂ G (Fin b) J₀ B Q T A D C :=
    x2RetainedNativeRecord1818 site y s speed z (fun _ => 0) w wp wc g p eZ
  obtain ⟨hFull,SY,hPivot,hReadP⟩ :=
    x2_retained_native_record1818 x site y s speed z (fun _ => 0) w wp wc
      g p hgp eZ L hy (hL g) (hRan g) (hU g) hs
      (fun u i => hZero u (.inl i)) (fun u i => hZero u (.inr (.inr i)))
  let O (u : G) := ((U (out u)).mkQ.comp (L u)).ker
  have hd (u : G) : Fintype.card (D u) ≤ o u := by
    have he := (Submodule.equivMapOfInjective (Ds u) (hDs u) (WP u)).finrank_eq
    change Fintype.card (Fin (finrank ℂ (WP u))) ≤ o u
    rw [Fintype.card_fin,he]
    exact hmS u
  have ha (u : G) : Fintype.card (A u) + o u ≤ m u := by
    change Fintype.card (Fin (finrank ℂ (W u))) + o u ≤ m u
    rw [Fintype.card_fin]
    exact hWL u
  have hh (u : G) := x2_retained_physical_budget1818 (A:=A) (D:=D) x u (out u)
    (L u) (hL u) (hRan u) (hI u (out u) (ho u)) (hmCard u) (hd u) (ha u)
  let e (u : G) : F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u := Classical.choice (hh u).1
  have hCount (u : G) : Fintype.card (D u)+Fintype.card (OC u)=finrank ℂ (O u) := (hh u).2
  have hPairDim (u v : G) (hne : u ≠ v) :
      finrank ℂ (U u) + finrank ℂ (U v) =
        Fintype.card (Fin b)+finrank ℂ (U u ⊓ U v : Submodule ℂ (Fin b → ℂ)) := by
    rw [hU,hU,hI u v hne,Fintype.card_fin]
    have := hPair u v hne
    omega
  have hInc (u : G) := x2_retained_same_owner_incidence1818 (L u) (hL u)
    (U u) (U (next u)) (U (out u)) (hRan u) (W u) (WP u) (Ds u)
    (h77 u).1 (h77 u).2.1 (hDis u) (hPairDim u (next u) (hn u)) (hPairDim u (out u) (ho u))
  have hNext := fun u => (hInc u).1
  have hOut := fun u => (hInc u).2.1
  have hDO := fun u => (hInc u).2.2.1
  have hStarO (u : G) (i : D u) : Ds u (nativeBasicLift0203 (E:=Q u ⊕ T u) (wp u i)) ∈ O u := by
    apply (hInc u).2.2.2
    refine ⟨_,?_,rfl⟩
    rw [← hWPspan u]
    exact Submodule.subset_span ⟨i,rfl⟩
  let Y (u : G) : Matrix (Fin b) (F u) ℂ := fun i l => (Rec.donor u).y l i
  have hY (u : G) : (Y u).mulVecLin = L u := hFull u
  have hWK (u : G) : ((U (next u)).mkQ.comp (Y u).mulVecLin).ker = W u := by
    rw [hY]
    exact (h77 u).1
  have hOK (u : G) : ((U (out u)).mkQ.comp (Y u).mulVecLin).ker = O u := by
    rw [hY]
  have hRK (u : G) : (Y u).mulVecLin.range ≤ U u := by
    simpa only [hY,hRan] using (le_rfl : U u ≤ U u)
  have hPnext (u : G) : (cotypeNeighborQuot1702 x (next u)).ker = U (next u) :=
    (cotype_neighbor_quot1702 x (next u) (hU (next u))).1
  have hWIn (u : G) (i : A u) :
      (cotypeBasicLift1444 (T:=Q u ⊕ T u) (fun j l => w u l j)).col i ∈ W u := by
    change nativeBasicLift0203 (E:=Q u ⊕ T u) (w u i) ∈ W u
    rw [← hWspan u]
    exact ⟨w u i, Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  have hWLI (u : G) : LinearIndependent ℂ
      (cotypeBasicLift1444 (T:=Q u ⊕ T u) (fun j l => w u l j)).col := hWLift u
  let v (u : G) (j : A u) : F (next u) → ℂ :=
    comp u ⟨nativeBasicLift0203 (E:=Q u ⊕ T u) (w u j),hWIn u j⟩
  have hv (u : G) (j : A u) (i : Fin b) :
      (∑ l, Rec.w u j l * y (site ⟨u,.inl l⟩) i) +
        (∑ l,v u j l * y (site ⟨next u,l⟩) i) = 0 :=
    hComp u ⟨nativeBasicLift0203 (E:=Q u ⊕ T u) (w u j),hWIn u j⟩ i
  exact ⟨x,y,Rec,v,e,SY,O,hPivot,hy₀,fun _ _ => rfl,hv,hCount,hstar,hPnext,
    fun u => (hWspan u).symm,hNext,hOut,hRK,hWK,hOK,hWIn,hStarO,hWLI,hPLift,hDO,hwp,hWc⟩

#print axioms x2_guard_payload_of_retained1818
end RectangularH3.X2
