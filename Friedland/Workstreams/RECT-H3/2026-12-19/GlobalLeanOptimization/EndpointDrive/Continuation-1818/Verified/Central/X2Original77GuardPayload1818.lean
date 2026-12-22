import X2CotypeOriginal77Retained1521
import X2GuardPayloadOfRetained1818
import X2ActualRetainedMarkedFrames1818
import X2RetainedPhysicalBudget1818
import X2RetainedSameOwnerIncidence1818
import X2InitialOwnerSlopes1818
import X2CotypeFullOutOrbit1444

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators

variable {G J₀ J : Type} [Fintype G] [DecidableEq G] [DecidableEq J₀]
variable {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable {b r : ℕ}
local notation "F" => Site0203 B Q T

/-- Construct the actual raw count guard from the original (77)
coefficient-space hypotheses. The source y, complementary frames and
retained x are chosen once. The third columns here seed the guard, not
an independently prescribed local rank witness. -/
theorem x2_original77_guard_payload1818
    (next out : G → G) (m : G → ℕ)
    (hmCard : ∀u,Fintype.card (F u)=m u)
    (hm : ∀u,m u ≤ b)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (ho : ∀u,u ≠ out u) (hno : ∀u,next u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (site : (Σu,F u) ↪ Fin r) (y₀ : Fin r → Fin b → ℂ)
    (speed : ∀u,F u → ℂ) (z : ∀u,F u → J₀ → ℂ)
    (W WP : ∀u,Submodule ℂ (F u → ℂ))
    (hBasic : ∀ u (x : F u → ℂ),x ∈ W u → ∀ j : Q u ⊕ T u,x (.inr j)=0)
    (hWP : ∀u,WP u ≤ W u) (star : ∀u,Q u ⊕ T u)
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
  intro s D0 Ds o hS hS0 hN hWL h0L hstarL hmS A D C OC EC
  obtain ⟨hs,hZero,hstar,_,hDs⟩ := x2_initial_owner_slope_guards1818 (B:=B) star
  let wAll (u : G) (a : W u) : B u → ℂ := fun i => (a : F u → ℂ) (.inl i)
  have hwAll (u : G) (a : W u) : Sum.elim (wAll u a) (fun _ => 0) ∈ W u := by
    have he : Sum.elim (wAll u a) (fun _ => 0) = (a : F u → ℂ) := by
      funext i
      rcases i with i|i
      · rfl
      · exact (hBasic u _ a.2 i).symm
    exact he.symm ▸ a.2
  obtain ⟨x,hU,hI,hDis,y,F₀,WC,comp,hy₀,hy,hComp,h77⟩ :=
    x2_cotype_original_77_retained1521 next out m hmCard hm hPair hn ho hno hTriple
      site y₀ W WP D0 Ds hWP hDs hS hS0 hN hWL h0L hstarL hmS wAll hwAll
  exact x2_guard_payload_of_retained1818 next out m hmCard hm hPair hn ho hno hTriple
    site y₀ speed z W WP hBasic hWP star g p hgp eZ hS hS0 hN hWL h0L hstarL hmS
    x hU hI hDis y F₀ WC comp hy₀ hy hComp h77

#print axioms x2_original77_guard_payload1818
end RectangularH3.X2
