import X2Original77CommonGuard1818
import X2CotypeGenericGuard1949

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule RectangularH3.Contact
open scoped BigOperators

variable {G J₀ J : Type} [Fintype G] [DecidableEq G] [DecidableEq J₀] [Fintype J₀]
variable {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable {b r : ℕ}
local notation "F" => Site0203 B Q T

/-- Actual original (77) supplies a fixed chart whose **genuine native
guard** holds on a principal open in that same raw ring. The exact
guard includes the previously non-polynomial neighboring kernel. -/
theorem x2_original77_generic_guard1949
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
    (∀u,finrank ℂ (WP u) ≤ o u) →
    let A := fun u => Fin (finrank ℂ (W u))
    let D := fun u => Fin (finrank ℂ (WP u))
    let C := fun u => Fin (finrank ℂ (W u) - finrank ℂ (WP u))
    let OC := fun u => Fin (o u - Fintype.card (D u))
    let EC := fun u => Fin (m u - (Fintype.card (A u) + o u))
    let Own := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let Next := fun u => Own (next u)
    let Out := fun u => Own (out u)
    let NB := fun (x : CotypeCoord1352 G b m → ℂ) u =>
      (cotypeUniversalIntersection1352 (Own u) (Next u)).map (eval x)
    let OB := fun (x : CotypeCoord1352 G b m → ℂ) u =>
      (cotypeUniversalIntersection1352 (Own u) (Out u)).map (eval x)
    let MB := fun (x : CotypeCoord1352 G b m → ℂ) u => (Own u).map (eval x)
    let Pnext := fun (x : CotypeCoord1352 G b m → ℂ) u => cotypeNeighborQuot1702 x (next u)
    let Raw := CotypeCoord1352 G b m ⊕ (Σu,CotypeOwnerSlot1444
      (B u) (Q u ⊕ T u) J₀ (A u) (D u) (OC u) (EC u) (C u)
      ((Fin b ↪ (Fin (m u) ⊕ Fin (m (next u)))) × (Fin (m u) ⊕ Fin (m (next u))))
      ((Fin b ↪ (Fin (m u) ⊕ Fin (m (out u)))) × (Fin (m u) ⊕ Fin (m (out u)))) (Fin (m u)))
    ∃ (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (b-m g))),
      Generic (cotypeNativeGuard1444 star e NB OB MB g p SY
        (cotypeOriginalThirdSplit1702 g p eZ) Pnext : (Raw → ℂ) → Prop) := by
  intro s D0 Ds o hS hS0 hN hWPcap A D C OC EC Own Next Out NB OB MB Pnext Raw
  obtain ⟨_,_,_,hD0,hDs⟩ := x2_initial_owner_slope_guards1818 (B:=B) (Q:=Q) (T:=T) star
  have hWL (u : G) : finrank ℂ (W u) + o u ≤ m u := by
    have h₁ := hPair u (next u) (hn u)
    have h₂ := hPair u (out u) (ho u)
    have h₃ := hTriple u
    change finrank ℂ (W u) + (m u + m (out u) - b) ≤ m u
    rw [← hN u]
    omega
  have h0L (u : G) : finrank ℂ ((W u).map (D0 u)) + o u ≤ m u := by
    rw [← (Submodule.equivMapOfInjective (D0 u) (hD0 u) (W u)).finrank_eq]
    exact hWL u
  have hstarL (u : G) : finrank ℂ ((W u).map (Ds u)) + o u ≤ m u := by
    rw [← (Submodule.equivMapOfInjective (Ds u) (hDs u) (W u)).finrank_eq]
    exact hWL u
  have hmS (u : G) : finrank ℂ ((WP u).map (Ds u)) ≤ o u := by
    rw [← (Submodule.equivMapOfInjective (Ds u) (hDs u) (WP u)).finrank_eq]
    exact hWPcap u
  obtain ⟨e,SY,t,_,_,_,_,_,_,_,hG⟩ :=
    x2_original77_common_guard1818 next out m hmCard hm hPair hn ho hno hTriple
      site y₀ speed z W WP hBasic hWP star g p hgp eZ hS hS0 hN hWL h0L hstarL hmS
  have ha (u : G) : Fintype.card (A u) = m u + m (next u) - b := by
    change Fintype.card (Fin (finrank ℂ (W u))) = _
    rw [Fintype.card_fin,hN u]
  have hOut (u : G) : Fintype.card (D u ⊕ OC u) = m u + m (out u) - b := by
    rw [Fintype.card_sum]
    change Fintype.card (Fin (finrank ℂ (WP u))) +
      Fintype.card (Fin (o u - Fintype.card (Fin (finrank ℂ (WP u))))) = o u
    simp only [Fintype.card_fin]
    omega
  exact ⟨e,SY,x2_cotype_generic_guard1949 next out star e hmCard ha hOut hm hPair hn ho hno hTriple
    g p SY (cotypeOriginalThirdSplit1702 g p eZ) t hG⟩

#print axioms x2_original77_generic_guard1949
end RectangularH3.X2
