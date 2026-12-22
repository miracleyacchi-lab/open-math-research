import X2OrdinaryComplementBlock0258
import X2PaperAmbientReceiver0225
import X2CotypeMixedNativeOrigin2253
import ContactOpen
import X2CotypeIntersectionNumerator1352
import X2MixedNativeLocalWitness2253
namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact
variable {K G S J₀ : Type} [Field K] [DecidableEq G] [Fintype S] [DecidableEq S]
variable {B Q T W WP OC EC WC : G→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable [∀u,Fintype (W u)]

theorem x2_ordinary_mixed_block_open0258
    (b : ℕ) (m : G→ℕ) (next out : G→G) (g u : G)
    (hgu : u≠g) (hgn : next u≠g) (hgo : out u≠g)
    (star : ∀v,Option (Q v⊕T v))
    (e : ∀v,Site0203 B Q T v ≃ W v ⊕ (WP v⊕OC v) ⊕ EC v)
    (pick : S↪B u) (p : Fin b ≃ Fin (m g) ⊕ S) :
    let Ω := Σ v : G, Fin b × Fin (m v)
    let V₁ v := ((Fin b ↪ (Fin (m v) ⊕ Fin (m (next v)))) × (Fin (m v) ⊕ Fin (m (next v))))
    let V₂ v := ((Fin b ↪ (Fin (m v) ⊕ Fin (m (out v)))) × (Fin (m v) ⊕ Fin (m (out v))))
    let Raw := Ω ⊕ (Σv,CotypeOwnerSlot1444 (B v) (Q v⊕T v) J₀ (W v) (WP v) (OC v) (EC v)
      (WC v) (V₁ v) (V₂ v) (Fin (m v)))
    let O (v : G) := x2LiteralOwnerMatrix0225 (K:=K) (m:=m) (b:=b) v
    let N v := cotypeUniversalIntersection1352 (O v) (O (next v))
    let D v := cotypeUniversalIntersection1352 (O v) (O (out v))
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e N D O
    let Y : Matrix (Fin b) S (MvPolynomial Raw K) := fun i l => orig (.y u (.inl (pick l)) i)
    let U : Matrix (Fin b) (Fin (m g)) (MvPolynomial Raw K) := (O g).map (rename Sum.inl)
    (∃ t₀ : Raw→K, Function.Injective (Y.map (eval t₀)).mulVecLin) →
    Generic (fun t : Raw→K => eval t (((Matrix.fromCols U Y).submatrix p.symm _root_.id).det)≠0) := by
  classical
  intro Ω V₁ V₂ Raw O N D orig Y U hw
  obtain ⟨t₀,hY⟩ := hw
  obtain ⟨Ug,hUg⟩ := x2_ordinary_complement_block0258 (Y.map (eval t₀)) hY p
  let x₀ : Ω→K := t₀ ∘ Sum.inl
  let x₁ (q : Ω) := if h:q.1=g then Ug q.2.1 (h ▸ q.2.2) else x₀ q
  let t : Raw→K := Sum.elim x₁ (t₀ ∘ Sum.inr)
  have hk (v : G) (hv:v≠g) : (O v).map (eval x₁)=(O v).map (eval x₀) := by
    ext i j
    change eval x₁ (X ⟨v,i,j⟩)=eval x₀ (X ⟨v,i,j⟩)
    simp only [eval_X,x₁,dif_neg hv]
  have hU : U.map (eval t)=Ug := by
    ext i j
    change eval t (rename Sum.inl (X (⟨g,i,j⟩ : Ω)))=Ug i j
    rw [eval_rename,eval_X]
    change x₁ ⟨g,i,j⟩=Ug i j
    simp only [x₁,dif_pos rfl]
  have hn : (N u).map (eval x₁)=(N u).map (eval x₀) := by
    change (cotypeUniversalIntersection1352 (O u) (O (next u))).map (eval x₁)=_
    rw [cotype_universal_intersection_eval1352,cotype_universal_intersection_eval1352,
      hk u hgu,hk (next u) hgn]
  have ho : (D u).map (eval x₁)=(D u).map (eval x₀) := by
    change (cotypeUniversalIntersection1352 (O u) (O (out u))).map (eval x₁)=_
    rw [cotype_universal_intersection_eval1352,cotype_universal_intersection_eval1352,
      hk u hgu,hk (out u) hgo]
  let v (s : CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀ (W u) (WP u) (OC u) (EC u)
      (WC u) (V₁ u) (V₂ u) (Fin (m u))) := t₀ (.inr ⟨u,s⟩)
  have hY' : Y.map (eval t)=Y.map (eval t₀) := by
    ext i l
    change eval t (orig (.y u (.inl (pick l)) i))=eval t₀ (orig (.y u (.inl (pick l)) i))
    rw [congrFun (x2_cotype_mixed_native_origin_read2253 star e N D O t) _,
      congrFun (x2_cotype_mixed_native_origin_read2253 star e N D O t₀) _]
    change cotypeMixedOwnerFrame2253 v (star u) (e u) ((N u).map (eval x₁))
        ((D u).map (eval x₁)) ((O u).map (eval x₁)) i (.inl (pick l)) =
      cotypeMixedOwnerFrame2253 v (star u) (e u) ((N u).map (eval x₀))
        ((D u).map (eval x₀)) ((O u).map (eval x₀)) i (.inl (pick l))
    rw [hn,ho,hk u hgu]
  let M := (Matrix.fromCols U Y).submatrix p.symm _root_.id
  have hm : M.map (eval t)=(Matrix.fromCols Ug (Y.map (eval t₀))).submatrix p.symm _root_.id := by
    have hf : (Matrix.fromCols U Y).map (eval t)=Matrix.fromCols (U.map (eval t)) (Y.map (eval t)) := by
      ext i l
      cases l <;> rfl
    change ((Matrix.fromCols U Y).map (eval t)).submatrix p.symm _root_.id = _
    rw [hf,hU,hY']
  have hp : eval t M.det ≠ 0 := by
    rw [(eval t).map_det]
    change (M.map (eval t)).det≠0
    rw [hm]
    exact hUg
  refine ⟨M.det,fun h=>hp (by rw [h,map_zero]),fun _ h=>h⟩
#print axioms x2_ordinary_mixed_block_open0258
end RectangularH3.X2
