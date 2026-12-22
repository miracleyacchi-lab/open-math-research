import X2PhysicalSourceBasis2033
import X2OriginalHeadBudget2033
import X2CotypeOriginalThirdSeed1702
import X2CotypeActualNativeChart1444
import X2CotypeRawOpen1352
import X2CotypeIntersectionNumerator1352


namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators

variable {G J₀ J : Type} [DecidableEq G] [DecidableEq J₀]
variable {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable {b r : ℕ}
local notation "F" => Site0203 B Q T

/-- Install the nonzero literal source cofactors and the protected
original third pivot without choosing any target owner plane. These
are the same raw slots subsequently completed by the joint Y seed. -/
theorem x2_initial_source_all2033
    (next out : G → G) (m : G → ℕ)
    (hmCard : ∀u,Fintype.card (F u)=m u)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (ho : ∀u,u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (speed : ∀u,F u → ℂ) (z : ∀u,F u → J₀ → ℂ)
    (W WP : ∀u,Submodule ℂ (F u → ℂ))
    (hBasic : ∀ u (x : F u → ℂ),x ∈ W u → ∀ j : Q u ⊕ T u,x (.inr j)=0)
    (hWP : ∀u,WP u ≤ W u) (star : ∀u,Q u ⊕ T u)
    (g p : G) (hgp : g ≠ p) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J) :
    let s := x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
    let Ds := fun u => markedPhysicalDiagonal1352 (s u) (s u (.inr (star u)))
    let o := fun u => m u + m (out u) - b
    (∀u,Disjoint ((WP u).map (Ds u)) (W u)) →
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
    let Raw := CotypeCoord1352 G b m ⊕ (Σu,CotypeOwnerSlot1444
      (B u) (Q u ⊕ T u) J₀ (A u) (D u) (OC u) (EC u) (C u)
      ((Fin b ↪ (Fin (m u) ⊕ Fin (m (next u)))) × (Fin (m u) ⊕ Fin (m (next u))))
      ((Fin b ↪ (Fin (m u) ⊕ Fin (m (out u)))) × (Fin (m u) ⊕ Fin (m (out u)))) (Fin (m u)))
    ∃ (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u) (q₀ : Raw → ℂ),
      let Rec := decodeNative0203 (x2CotypeNativeChart1444 (WC:=C) star e NB OB MB q₀)
      (∀u,(cotypeOwnerSource1444 (fun j => q₀ (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0) ∧
      (∀u,Function.Injective (Rec.donor u).slope) ∧
      (∀u (l : B u),(Rec.donor u).slope (.inl l) ≠ Rec.anchor u) ∧
      (∀u (l : T u),(Rec.donor u).slope (.inr (.inr l)) ≠ Rec.anchor u) ∧
      Function.Bijective (frameTop0203 (cotypeOriginalThirdSplit1702 g p eZ)
        (nativeZUsed0203 Rec g p)) := by
  classical
  intro s Ds o hS hN hWPcap A D C OC EC Own Next Out NB OB MB Raw
  obtain ⟨hWL,_,_,_,_,hOut⟩ :=
    x2_original_head_budget2033 next out m hPair hn ho hTriple W WP star hN hWPcap
  obtain ⟨hs,hz,hstar,_,hDs⟩ := x2_initial_owner_slope_guards1818 (B:=B) (Q:=Q) (T:=T) star
  have hCard (u : G) : Fintype.card (F u) = Fintype.card (A u ⊕ (D u ⊕ OC u) ⊕ EC u) := by
    have ha : Fintype.card (A u) = finrank ℂ (W u) := Fintype.card_fin _
    have he : Fintype.card (EC u) = m u - (Fintype.card (A u) + o u) := Fintype.card_fin _
    have ho : Fintype.card (D u ⊕ OC u) = o u := hOut u
    rw [hmCard u,Fintype.card_sum,Fintype.card_sum,he,ha,ho]
    have hL : finrank ℂ (W u) + o u ≤ m u := hWL u
    omega
  let e (u : G) := Fintype.equivOfCardEq (hCard u)
  let R : X2RawReceiver0134 ℂ G (Fin b) J₀ B Q T A D C :=
    ⟨fun u => ⟨s u,speed u,fun _ => 0,z u⟩,0,0,0,0⟩
  let Rz := cotypeOriginalThirdSeed1702 R g p eZ
  have hSource (u : G) := x2_physical_source_basis2033
    (U:=OC u) (E:=EC u)
    (VN:=((Fin b ↪ (Fin (m u) ⊕ Fin (m (next u)))) × (Fin (m u) ⊕ Fin (m (next u)))))
    (VO:=((Fin b ↪ (Fin (m u) ⊕ Fin (m (out u)))) × (Fin (m u) ⊕ Fin (m (out u)))))
    (VV:=Fin (m u)) (W u) (WP u) (hWP u) (hBasic u)
    (s u) (speed u) (Rz.donor u).z 0 (star u) (hstar u) (hDs u) (hS u) (e u)
  choose q hD hsl _ hThird hA using hSource
  let q₀ : Raw → ℂ := Sum.elim 0 (fun j => q j.1 j.2)
  let Rec := decodeNative0203 (x2CotypeNativeChart1444 (WC:=C) star e NB OB MB q₀)
  have hZ (u : G) : (Rec.donor u).z = (Rz.donor u).z := funext (fun l => funext (hThird u l))
  have hSl (u : G) : (Rec.donor u).slope = s u := funext (hsl u)
  have hAnc (u : G) : Rec.anchor u = 0 := hA u
  refine ⟨e,q₀,hD,fun u => ?_,fun u l => ?_,fun u l => ?_,?_⟩
  · rw [hSl u]; exact hs u
  · rw [hSl u,hAnc u]; exact hz u _
  · rw [hSl u,hAnc u]; exact hz u _
  · unfold nativeZUsed0203
    rw [hZ g,hZ p]
    exact (cotype_original_third_seed1702 R g p hgp eZ).1

#print axioms x2_initial_source_all2033
end RectangularH3.X2
