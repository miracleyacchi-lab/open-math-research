import X2CotypeInitialSourceAll2033
import X2CotypeJointYSeed2033
import X2LiteralPivotOneRaw2033
import X2CotypeGenericFromSameSeed2033

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule RectangularH3.Contact
open scoped BigOperators

variable {G J₀ J L : Type} [Fintype L] [Fintype G] [DecidableEq G] [DecidableEq J₀] [Fintype J₀]
variable {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable {b r : ℕ}
local notation "F" => Site0203 B Q T

/-- Construct one principal open of actual native guards from the original
marked source spaces, fixing a top split jointly with every supplied
concrete local receiver bank. No old full (77) seed object is imported. -/
theorem x2_original77_one_raw_generic_guard2033
    (next out : G → G) (m : G → ℕ)
    (hmCard : ∀u,Fintype.card (F u)=m u)
    (hm : ∀u,m u ≤ b)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (ho : ∀u,u ≠ out u) (hno : ∀u,next u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (speed : ∀u,F u → ℂ) (z : ∀u,F u → J₀ → ℂ)
    (W WP : ∀u,Submodule ℂ (F u → ℂ))
    (hBasic : ∀ u (x : F u → ℂ),x ∈ W u → ∀ j : Q u ⊕ T u,x (.inr j)=0)
    (hWP : ∀u,WP u ≤ W u) (star : ∀u,Q u ⊕ T u)
    (g p : G) (hgp : g ≠ p) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
    (Y : L → (F g → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (hY : ∀ l,Function.Injective (Y l)) :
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
    let Pnext := fun (x : CotypeCoord1352 G b m → ℂ) u => cotypeNeighborQuot1702 x (next u)
    let Raw := CotypeCoord1352 G b m ⊕ (Σu,CotypeOwnerSlot1444
      (B u) (Q u ⊕ T u) J₀ (A u) (D u) (OC u) (EC u) (C u)
      ((Fin b ↪ (Fin (m u) ⊕ Fin (m (next u)))) × (Fin (m u) ⊕ Fin (m (next u))))
      ((Fin b ↪ (Fin (m u) ⊕ Fin (m (out u)))) × (Fin (m u) ⊕ Fin (m (out u)))) (Fin (m u)))
    ∃ (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (b-m g))),
      Generic (cotypeNativeGuard1444 star e NB OB MB g p SY
        (cotypeOriginalThirdSplit1702 g p eZ) Pnext : (Raw → ℂ) → Prop) ∧
      ∀ l,Function.Bijective (frameTop0203 SY (Y l)) := by
  intro s Ds o hS hN hWPcap A D C OC EC Own Next Out NB OB MB Pnext Raw
  obtain ⟨_,_,_,_,ha,hOut⟩ :=
    x2_original_head_budget2033 next out m hPair hn ho hTriple W WP star hN hWPcap
  obtain ⟨e,q₀,hD,hs,hA,hB,hZ⟩ :=
    x2_initial_source_all2033 next out m hmCard hPair hn ho hTriple speed z W WP hBasic hWP
      star g p hgp eZ hS hN hWPcap
  let SZ : ZTopSplit0203 ℂ B Q T g p J₀ J := cotypeOriginalThirdSplit1702 g p eZ
  obtain ⟨t,hI,hSl,hTh,hAnc,hSrc⟩ :=
    x2_cotype_joint_y_seed2033 next out star e hmCard ha hOut hm hPair hn ho hno hTriple q₀ hD
  let R (q : Raw → ℂ) := decodeNative0203 (x2CotypeNativeChart1444 (WC:=C) star e NB OB MB q)
  have hsl (u : G) : ((R t).donor u).slope = ((R q₀).donor u).slope := funext (hSl u)
  have hz (u : G) : ((R t).donor u).z = ((R q₀).donor u).z := funext (fun l => funext (hTh u l))
  have hAnc' (u : G) : (R t).anchor u = (R q₀).anchor u := hAnc u
  have hZT : Function.Bijective (frameTop0203 SZ (nativeZUsed0203 (R t) g p)) := by
    unfold nativeZUsed0203
    rw [hz g,hz p]
    exact hZ
  have hDim : finrank ℂ (Fin b → ℂ) = finrank ℂ (F g → ℂ) + finrank ℂ (Fin (b-m g) → ℂ) := by
    rw [Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,hmCard g,Module.finrank_fin_fun]
    have h := hm g
    omega
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨SY,hP,hTop⟩ := x2_literal_pivot_one_raw2033
    (R t) g p SZ hDim Y hY (hI g) hZT
    (fun u => by rw [hsl u]; exact hs u)
    (fun u l => by rw [hsl u,hAnc' u]; exact hA u l)
    (fun u l => by rw [hsl u,hAnc' u]; exact hB u l)
  have hdt (u : G) : (cotypeOwnerSource1444 (fun j => t (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0 := by
    rw [hSrc]
    exact hD u
  exact ⟨e,SY,x2_cotype_generic_from_same_seed2033 next out star e hmCard ha
    hm hPair hn ho hno hTriple g p SY SZ t hdt hP hI,hTop⟩

#print axioms x2_original77_one_raw_generic_guard2033
end RectangularH3.X2
