import X2StarlessSelectedBankData0933
import X2LiteralThreeFixedBanks0338
import X2ActualEmptyWPJSlots0225
import X2ShortReceiverFixedSplit0258
import X2OrdinaryMixedBlockOpen0258
import Mathlib.Data.Complex.Basic
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Module Submodule RectangularH3.EarlyTransport46 RectangularH3.Contact
variable {a b R : ℕ} {J₀ S : Type} [Fintype S] [DecidableEq S]
variable {B Q T W WP OC EC WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "Ω" => (Σ v : Fin a,Fin b × Fin (M v))
local notation "VB" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- Exceptional starless j is NOT an ordinary receiver. Its Out plane
is the actual receiver g, fixed by the given SY. Construct both original
banks and the selected literal projection together in the same raw ring.
The selected frame cannot be proved by replacing Ug afterwards. -/
theorem x2_starless_selected_raw_witness0933
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (j g : Fin a) (hg : (G.trans (finRotate a)) j=g)
    (hn : j≠finRotate a j) (ho : j≠(G.trans (finRotate a)) j)
    (hno : finRotate a j≠(G.trans (finRotate a)) j)
    (hD : ∀v,2≤M v+M (finRotate a v)-b)
    (hDout : ∀v,M v+M (finRotate a v)-b < b-M ((G.trans (finRotate a)) v))
    (star : ∀v,Option (Q v⊕T v)) (hNone : star j=none) [IsEmpty (WP j)]
    (e : ∀v,F v ≃ W v ⊕ (WP v⊕OC v) ⊕ EC v)
    (hA : Fintype.card (W j)=M j+M (finRotate a j)-b)
    (hO : Fintype.card (WP j⊕OC j)=M j+M ((G.trans (finRotate a)) j)-b)
    (hMj : M j=Fintype.card (F j))
    (hMg : M g=Fintype.card (F g))
    (w : W j→B j→ℂ) (hw : LinearIndependent ℂ w) (pick : S↪B j)
    (p : Fin b ≃ Fin (M g) ⊕ S)
    (SY : YTopSplit0203 ℂ B Q T g (Fin b) S) :
    let next := finRotate a
    let out := G.trans next
    let V₁ v := VB (M v) (M (next v))
    let V₂ v := VB (M v) (M (out v))
    let Slots v := CotypeOwnerSlot1444 (B v) (Q v⊕T v) J₀ (W v) (WP v) (OC v) (EC v)
      (WC v) (V₁ v) (V₂ v) (Fin (M v))
    let O (v : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) v
    let N v := cotypeUniversalIntersection1352 (O v) (O (next v))
    let D v := cotypeUniversalIntersection1352 (O v) (O (out v))
    ∃ (x : Ω→ℂ) (v : Slots j→ℂ) (Jj : (F j→ℂ)→ₗ[ℂ](Fin b→ℂ)),
      (∀ l i, cotypeMixedOwnerFrame2253 v (star j) (e j)
        ((N j).map (eval x)) ((D j).map (eval x)) ((O j).map (eval x)) i l
        = Jj (Pi.basisFun ℂ (F j) l) i) ∧
      ((Matrix.fromCols ((O g).map (eval x))
        (fun i l=>Jj (Pi.basisFun ℂ (F j) (.inl (pick l))) i)).submatrix p.symm _root_.id).det≠0 := by
  classical
  subst g
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro next out V₁ V₂ Slots O N D
  obtain ⟨hm,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  have hS : b=M (out j)+Fintype.card S := by
    have h := Fintype.card_congr p
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
    exact h
  obtain ⟨Ui,Ug,P,Jj,hKer,hdi,hdg,hdj,hY,hWk,hDis,hN,hO',hQ,hSel⟩ :=
    x2_starless_selected_bank_data0933 ha G j ((G.trans (finRotate a)) j) rfl
      hD hDout hA hMj hMg w hw pick p SY
  obtain ⟨x,_,hRO,hRN,hRX⟩ := x2_literal_three_fixed_banks0338 M j (next j) (out j) hn ho hno hm
    Jj.range Ui Ug hdj hdi hdg
  rw [←hKer] at hRX
  have hSize : Fintype.card (OC j)+Fintype.card S=Fintype.card (F j) := by
    rw [Fintype.card_sum,Fintype.card_eq_zero,zero_add] at hO
    change Fintype.card (OC j)=M j+M (out j)-b at hO
    have hPj := hPair j (out j)
    change b≤M j+M (out j) at hPj
    rw [←hMj,hO]
    omega
  obtain ⟨v,hv,_,_,_,_,_,_,_⟩ := x2_actual_emptyWP_j_slots0225 (C:=WC j) (J₀:=J₀)
    (O j) (O (next j)) (O (out j)) x Jj P Ui w hw 0 0 0 0 (e j) hSize hY hN hO'
    hRO hRN hRX hWk hQ hDis
  refine ⟨x,v,Jj,?_,?_⟩
  · rw [hNone]
    exact hv
  · exact x2_actual_bank_projection_det0338 ((O (out j)).map (eval x))
      (fun i l=>Jj (Pi.basisFun ℂ (F j) (.inl (pick l))) i) p P hRX.symm hSel
#print axioms x2_starless_selected_raw_witness0933
end RectangularH3.X2
