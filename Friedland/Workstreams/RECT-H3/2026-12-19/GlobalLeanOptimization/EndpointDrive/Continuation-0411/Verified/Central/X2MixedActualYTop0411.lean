import X2ActualWitnessTopSplit1949
import X2MixedActualLocalSeed0338
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Module Submodule RectangularH3.EarlyTransport46 RectangularH3.Contact
variable {a b R : ℕ} {J₀ : Type}
variable {B Q T W WP OC EC WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "Ω" => (Σ v : Fin a,Fin b × Fin (M v))
local notation "VB" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- The genuine physical g-frame, completed from the actual original
mixed local seed. Choose a single top split simultaneously valid also
for the finite protected Hall g-frames on their literal labels. -/
theorem x2_mixed_actual_y_top0411
    (ha : 0<a) (G : Equiv.Perm (Fin a))
    (g : Fin a) (hn : g≠finRotate a g) (ho : g≠(G.trans (finRotate a)) g)
    (hno : finRotate a g≠(G.trans (finRotate a)) g)
    (hD : ∀v,2≤M v+M (finRotate a v)-b)
    (hDout : ∀v,M v+M (finRotate a v)-b < b-M ((G.trans (finRotate a)) v))
    (star : ∀v,Option (Q v⊕T v)) (hNone : star g=none→IsEmpty (WP g))
    (e : ∀v,F v ≃ W v ⊕ (WP v⊕OC v) ⊕ EC v)
    (hA : Fintype.card (W g)=M g+M (finRotate a g)-b)
    (hO : Fintype.card (WP g⊕OC g)=M g+M ((G.trans (finRotate a)) g)-b)
    (hM : M g=Fintype.card (F g))
    (hDcap : Fintype.card (WP g)≤Fintype.card (W g))
    (hBcap : Fintype.card (W g)+Fintype.card (WP g)≤Fintype.card (B g))
    (hb : M g ≤ b) {L : Type} [Fintype L]
    (Yg : L → (F g→ℂ) →ₗ[ℂ] (Fin b→ℂ))
    (hYg : ∀l,Function.Injective (Yg l)) :
    let next := finRotate a
    let out := G.trans next
    let V₁ v := VB (M v) (M (next v))
    let V₂ v := VB (M v) (M (out v))
    let Slots v := CotypeOwnerSlot1444 (B v) (Q v⊕T v) J₀ (W v) (WP v) (OC v) (EC v)
      (WC v) (V₁ v) (V₂ v) (Fin (M v))
    let Raw := Ω ⊕ (Σv,Slots v)
    let O (v : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) v
    let N v := cotypeUniversalIntersection1352 (O v) (O (next v))
    let D v := cotypeUniversalIntersection1352 (O v) (O (out v))
    let NB := fun (x : Ω → ℂ) v => (N v).map (eval x)
    let OB := fun (x : Ω → ℂ) v => (D v).map (eval x)
    let MB := fun (x : Ω → ℂ) v => (O v).map (eval x)
    let Rec := fun t : Raw→ℂ => decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)


    ∃ (SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (b-M g))) (t : Raw→ℂ),
      Function.Bijective (frameTop0203 SY (nativeYMarked0203 (Rec t) g)) ∧
      (∀ l, Function.Bijective (frameTop0203 SY (Yg l))) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  intro next out V₁ V₂ Slots Raw O N D NB OB MB Rec
  obtain ⟨t,hY,_⟩ := x2_mixed_actual_local_seed0338 ha G g hn ho hno hD hDout
    star hNone e hA hO hM hDcap hBcap
  let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e N D O
  have he : (Matrix.of (fun i l => orig (.y g l i))).map (eval t) =
      Matrix.of (fun i l=>((Rec t).donor g).y l i) := by
    ext i l
    change eval t (orig (.y g l i))=_
    exact congrFun (x2_cotype_mixed_native_origin_read2253 star e N D O t) (.y g l i)
  have hFull : nativeYMarked0203 (Rec t) g = nativeFullY0203 ((Rec t).donor g) := by
    apply LinearMap.ext
    intro v
    funext r
    simp only [nativeYMarked0203,nativeFullY0203,Fintype.linearCombination_apply,
      Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  have hI : Function.Injective (nativeYMarked0203 (Rec t) g) := by
    rw [hFull]
    change Function.Injective (Matrix.of (fun i l=>((Rec t).donor g).y l i)).mulVec
    rw [←he]
    exact hY
  let Bnk : Option L → (F g→ℂ) →ₗ[ℂ] (Fin b→ℂ) := fun l=>
    l.elim (nativeYMarked0203 (Rec t) g) Yg
  have hBnk (l : Option L) : Function.Injective (Bnk l) := by
    cases l with
    | none => exact hI
    | some l => exact hYg l
  have hDim : finrank ℂ (Fin b→ℂ) = finrank ℂ (F g→ℂ) + finrank ℂ (Fin (b-M g)→ℂ) := by
    rw [Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,←hM,Module.finrank_fin_fun]
    omega
  obtain ⟨SY,hTop⟩ := actual_witness_top_split1858 Bnk none hBnk hDim
  exact ⟨SY,t,hTop none,fun l=>hTop (.some l)⟩
#print axioms x2_mixed_actual_y_top0411
end RectangularH3.X2
