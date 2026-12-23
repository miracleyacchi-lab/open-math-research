import X2StarlessSelectedRawWitness0933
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
theorem x2_starless_selected_raw_open0933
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
    let Raw := Ω ⊕ (Σv,Slots v)
    let O (v : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) v
    let N v := cotypeUniversalIntersection1352 (O v) (O (next v))
    let D v := cotypeUniversalIntersection1352 (O v) (O (out v))
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e N D O
    let Y : Matrix (Fin b) S (MvPolynomial Raw ℂ) := fun i l => orig (.y j (.inl (pick l)) i)
    let U : Matrix (Fin b) (Fin (M g)) (MvPolynomial Raw ℂ) := (O g).map (rename Sum.inl)
    Generic (fun t : Raw→ℂ => eval t (((Matrix.fromCols U Y).submatrix p.symm _root_.id).det)≠0) := by
  classical
  subst g
  intro next out V₁ V₂ Slots Raw O N D orig Y U
  obtain ⟨x,v,Jj,hv,hdet⟩ := x2_starless_selected_raw_witness0933 (J₀:=J₀) (WC:=WC)
    ha G j ((G.trans (finRotate a)) j) rfl hn ho hno hD hDout star hNone e hA hO hMj hMg w hw pick p SY
  let vals (u : Fin a) : Slots u→ℂ := fun l=>if h:u=j then v (h ▸ l) else 0
  let t : Raw→ℂ := Sum.elim x (fun q=>vals q.1 q.2)
  let C : Matrix (Fin b) S ℂ := fun i l=>Jj (Pi.basisFun ℂ (F j) (.inl (pick l))) i
  have hval : vals j=v := by funext l; simp [vals]
  have hYE : Y.map (eval t)=C := by
    ext i l
    change eval t (orig (.y j (.inl (pick l)) i))=_
    rw [congrFun (x2_cotype_mixed_native_origin_read2253 star e N D O t) _]
    change cotypeMixedOwnerFrame2253 (vals j) (star j) (e j)
      ((N j).map (eval x)) ((D j).map (eval x)) ((O j).map (eval x)) i (.inl (pick l)) = _
    rw [hval]
    exact hv (.inl (pick l)) i
  have hUE : U.map (eval t)=(O (out j)).map (eval x) := by
    ext i l
    change eval t (rename Sum.inl ((O (out j)) i l))=_
    rw [eval_rename]
    rfl
  let L := (Matrix.fromCols U Y).submatrix p.symm _root_.id
  have hd : eval t L.det≠0 := by
    rw [(eval t).map_det]
    have hEq : L.map (eval t)=(Matrix.fromCols ((O (out j)).map (eval x)) C).submatrix p.symm _root_.id := by
      have hh : (Matrix.fromCols U Y).map (eval t)=Matrix.fromCols (U.map (eval t)) (Y.map (eval t)) := by
        ext i l
        cases l <;> rfl
      change ((Matrix.fromCols U Y).map (eval t)).submatrix p.symm _root_.id=_
      rw [hh,hUE,hYE]
    change (L.map (eval t)).det≠0
    rw [hEq]
    exact hdet
  exact ⟨L.det,fun h=>hd (by rw [h,map_zero]),fun _ h=>h⟩
#print axioms x2_starless_selected_raw_open0933
end RectangularH3.X2
