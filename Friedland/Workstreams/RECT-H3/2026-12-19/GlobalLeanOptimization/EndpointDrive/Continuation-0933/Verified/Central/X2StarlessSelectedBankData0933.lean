import X2StarlessLiteralSelected0338
import X2LiteralThreeFixedBanks0338
import X2ActualEmptyWPJSlots0225
import X2ShortReceiverFixedSplit0258
import X2OrdinaryMixedBlockOpen0258
import Mathlib.Data.Complex.Basic
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Module Submodule RectangularH3.EarlyTransport46 RectangularH3.Contact
variable {a b R : ℕ} {J₀ S : Type} [Fintype S]
variable {B Q T W WP OC EC WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "Ω" => (Σ v : Fin a,Fin b × Fin (M v))
local notation "VB" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- Exceptional starless j is NOT an ordinary receiver. Its Out plane
is the actual receiver g, fixed by the given SY. Construct both original
banks and the selected literal projection together in the same raw ring.
The selected frame cannot be proved by replacing Ug afterwards. -/
theorem x2_starless_selected_bank_data0933
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (j g : Fin a) (hg : (G.trans (finRotate a)) j=g)
    (hD : ∀v,2≤M v+M (finRotate a v)-b)
    (hDout : ∀v,M v+M (finRotate a v)-b < b-M ((G.trans (finRotate a)) v))
    (hA : Fintype.card (W j)=M j+M (finRotate a j)-b)
    (hMj : M j=Fintype.card (F j))
    (hMg : M g=Fintype.card (F g))
    (w : W j→B j→ℂ) (hw : LinearIndependent ℂ w) (pick : S↪B j)
    (p : Fin b ≃ Fin (M g) ⊕ S)
    (SY : YTopSplit0203 ℂ B Q T g (Fin b) S) :
    let next := finRotate a
    let lift := nativeBasicLift0203 (K:=ℂ) (B:=B j) (E:=Q j⊕T j)
    let Wj := Submodule.span ℂ (Set.range (lift ∘ w))
    ∃ (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](S→ℂ))
      (Jj : (F j→ℂ)→ₗ[ℂ](Fin b→ℂ)),
      P.ker=Ug ∧ finrank ℂ Ui=M (next j) ∧ finrank ℂ Ug=M g ∧ finrank ℂ Jj.range=M j ∧
      Function.Surjective (P.comp Jj) ∧
      (Ui.mkQ.comp Jj).ker=Wj ∧ Disjoint (P.comp Jj).ker Wj ∧
      Jj.range⊔Ui=⊤ ∧ Jj.range⊔P.ker=⊤ ∧
      (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker ∧
      Function.Surjective (P.comp (Matrix.of (fun i l=>Jj (Pi.basisFun ℂ (F j) (.inl (pick l))) i)).mulVecLin) := by
  classical
  subst g
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro next lift Wj
  let out := G.trans next
  obtain ⟨hm,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  have hS : b=M (out j)+Fintype.card S := by
    have h := Fintype.card_congr p
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
    exact h
  have hPi := hPair (next j) (out j)
  have hPj := hPair j (out j)
  change b≤M (next j)+M (out j) at hPi
  change b≤M j+M (out j) at hPj
  obtain ⟨Ui,Ug,P,Jref,hKer,hPiU,hdi,hdg,_,_⟩ :=
    x2_short_receiver_fixed_split0258 SY (n:=M (next j)) (by omega) (hm (next j))
  rw [←hMg] at hdg
  have hPij := hPair j (next j)
  change b≤M j+M (next j) at hPij
  have hDJ : ∀u,2≤M u+M (next u)-b := hD
  have hDOutJ : M j+M (next j)-b < b-M (out j) := hDout j
  have hdim : Fintype.card (F j)+finrank ℂ Ui=b+Fintype.card (W j) := by
    rw [←hMj,hdi,hA]
    change M j+M (next j)=b+(M j+M (next j)-b)
    omega
  have hK : Fintype.card S≤Fintype.card (F j) := by
    rw [←hMj]
    omega
  have hW : Fintype.card (W j)≤Fintype.card S := by
    rw [hA]
    change M j+M (next j)-b≤Fintype.card S
    omega
  obtain ⟨Jj,hJI,hY,hWk,hDis,hN,hO',hQ,hSel⟩ :=
    x2_starless_literal_selected0338 (T:=Q j⊕T j) Ui P w hw pick hPiU hdim hK hW
  have hdj : finrank ℂ Jj.range=M j := by
    rw [LinearMap.finrank_range_of_inj hJI,Module.finrank_fintype_fun_eq_card,hMj]
  exact ⟨Ui,Ug,P,Jj,hKer,hdi,hdg,hdj,hY,hWk,hDis,hN,hO',hQ,hSel⟩
#print axioms x2_starless_selected_bank_data0933
end RectangularH3.X2
