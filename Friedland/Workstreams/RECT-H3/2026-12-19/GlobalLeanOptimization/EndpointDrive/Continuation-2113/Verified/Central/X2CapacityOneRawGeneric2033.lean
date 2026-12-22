import X2OneRawPhysicalGeneric2033
import X2PhysicalPairBanksR21858

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule RectangularH3.Contact
open scoped BigOperators

variable {G J₀ J L : Type} [Fintype L] [Fintype G] [DecidableEq G] [DecidableEq J₀] [Fintype J₀]
variable {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable {b r : ℕ}
local notation "F" => Site0203 B Q T

/-- The original paired/single budget supplies W/W′ on the same
basic labels and the exact star and zero diagonals. No caller-supplied
subspaces or transversality remain in the native principal-open input. -/
theorem x2_capacity_one_raw_generic_guard2033
    (next out : G → G) (m : G → ℕ)
    (hmCard : ∀u,Fintype.card (F u)=m u)
    (hm : ∀u,m u ≤ b)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (ho : ∀u,u ≠ out u) (hno : ∀u,next u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (speed : ∀u,F u → ℂ) (z : ∀u,F u → J₀ → ℂ)
    (single : G → ℕ)
    (hSingle : ∀u, single u ≤ m u + m (next u) - b)
    (hBudget : ∀u, 2*(m u + m (next u) - b) - single u ≤ Fintype.card (B u))
    (hMarked : ∀u, m u + m (next u) - b - single u ≤ m u + m (out u) - b)
    (star : ∀u,Q u ⊕ T u)
    (g p : G) (hgp : g ≠ p) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
    (Y : L → (F g → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (hY : ∀ l,Function.Injective (Y l)) :
    let o := fun u => m u + m (out u) - b
    ∃ W WP : ∀u,Submodule ℂ (F u → ℂ),
    (∀u,finrank ℂ (W u) = m u + m (next u) - b) ∧
    (∀u,finrank ℂ (WP u) = m u + m (next u) - b - single u) ∧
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
  intro o
  let s := x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
  obtain ⟨hs,hz,_,_,_⟩ := x2_initial_owner_slope_guards1818 (B:=B) (Q:=Q) (T:=T) star
  have hBank (u : G) := x2_physical_pair_banks1858
    (m u + m (next u) - b) (single u) (hSingle u) (hBudget u) (s u) (star u) (hs u) (hz u)
  choose W WP hBasic hWP hWdim hWPdim hS _ using hBank
  have hcap (u : G) : finrank ℂ (WP u) ≤ o u := by
    rw [hWPdim]
    exact hMarked u
  refine ⟨W,WP,hWdim,hWPdim,?_⟩
  exact x2_original77_one_raw_generic_guard2033 next out m hmCard hm hPair hn ho hno hTriple
    speed z W WP hBasic hWP star g p hgp eZ Y hY hS (fun u => (hWdim u).symm) hcap

#print axioms x2_capacity_one_raw_generic_guard2033
end RectangularH3.X2
