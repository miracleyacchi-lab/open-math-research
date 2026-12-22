import X2CotypeMixedNativeOrigin2253
import X2ActualNormalizedReceiver0203

namespace RectangularH3.X2
open Matrix
open scoped BigOperators

variable {K G I₀ J₀ I J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]

local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))


variable {B₀ T₀ A₀ D₀ U₀ E₀ H₀ N₀ Vₙ Vₒ Vₘ : Type*}
  [Fintype B₀] [Fintype T₀] [DecidableEq B₀] [DecidableEq T₀]
  [Fintype A₀] [Fintype Vₙ] [Fintype Vₒ] [Fintype Vₘ]

/-- Exactly the y row of the mixed native chart, on the same raw slots.
For some q this is the original pointed frame, for none the actual
starless frame with the anchor occupying no physical slot. -/
def cotypeMixedOwnerFrame2253
    (t : CotypeOwnerSlot1444 B₀ T₀ J₀ A₀ D₀ U₀ E₀ H₀ Vₙ Vₒ Vₘ → K)
    (star : Option T₀)
    (e : B₀ ⊕ T₀ ≃ A₀ ⊕ (D₀ ⊕ U₀) ⊕ E₀)
    (Next : Matrix N₀ Vₙ K) (Out : Matrix N₀ Vₒ K) (Own : Matrix N₀ Vₘ K) :
    Matrix N₀ (B₀⊕T₀) K :=
  let src := (cotypeFullOutSource1444 (cotypeBasicLift1444 (fun b j => t (.w b j)))
    (fun i j => t (.wp i j))
    (cotypeBasicCleared1419 (fun b => t (.slope (.inl b)))
      (star.elim (t .anchor) (fun j => t (.slope (.inr j)))))
    (fun i j => t (.outRest i j)) (fun i j => t (.rest i j))).submatrix id e
  (cotypeTarget1419 Next Out Own (fun i j => t (.nxtCoef i j))
    (fun i j => t (.outCoef i j)) (fun i j => t (.ownCoef i j))).submatrix id e * src.adjugate

/-- Insert only the physical records needed by one H₀ rank test into the
same global raw ring. The inactive owners need not satisfy an unrelated
cotype-at-this-witness condition: their slopes/third rows are assigned
literally to retain the native pivot. Active owners are admitted by the
fixed e owner proof, with no change to their source or target columns. -/
theorem x2_mixed_native_local_witness2253
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : (Ω → K) → ∀u,Matrix I₀ (V₁ u) K)
    (Out : (Ω → K) → ∀u,Matrix I₀ (V₂ u) K)
    (Own : (Ω → K) → ∀u,Matrix I₀ (V₃ u) K)
    (x : Ω → K) (Active : G → Prop)
    (g p : G) (hg : Active g)
    (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (hP : NativePivotGuard0203 A g p SY SZ)
    (hOwner : ∀u, Active u → ∃ v : Slots u → K,
      (∀ l j,cotypeMixedOwnerFrame2253 v (star u) (e u) (Next x u) (Out x u) (Own x u) j l =
        (A.donor u).y l j) ∧
      (∀ l,v (.slope l) = (A.donor u).slope l) ∧
      (∀ l,v (.speed l) = (A.donor u).speed l) ∧
      (∀ l j,v (.third l j) = (A.donor u).z l j) ∧
      (∀ l b,v (.w b l) = A.w u l b) ∧
      (∀ l b,∑ k : W u, v (.w b k) * v (.wp k l) = A.wp u l b) ∧
      (∀ l b,∑ k : W u, v (.w b k) * v (.wc k l) = A.wc u l b) ∧
      v .anchor = A.anchor u) :
    ∃ t : Raw → K,
      let R := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t)
      (t ∘ Sum.inl = x) ∧
      nativeZUsed0203 R g p = nativeZUsed0203 A g p ∧
      NativePivotGuard0203 R g p SY SZ ∧
      ∀u, Active u → R.donor u = A.donor u ∧ R.w u = A.w u ∧
        R.wp u = A.wp u ∧ R.wc u = A.wc u ∧ R.anchor u = A.anchor u := by
  classical
  let zeroSlot (u : G) : Slots u → K
    | .slope l => (A.donor u).slope l
    | .speed l => (A.donor u).speed l
    | .third l j => (A.donor u).z l j
    | .anchor => A.anchor u
    | _ => 0
  let v (u : G) : Slots u → K := if h : Active u then Classical.choose (hOwner u h) else zeroSlot u
  let t : Raw → K := Sum.elim x (fun q => v q.1 q.2)
  let R := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t)
  have hvS (u : G) : (R.donor u).slope = (A.donor u).slope := by
    funext l
    change v u (.slope l) = _
    by_cases h : Active u
    · simp only [v,dif_pos h]
      exact (Classical.choose_spec (hOwner u h)).2.1 l
    · simp only [v,dif_neg h,zeroSlot]
  have hvD (u : G) : (R.donor u).speed = (A.donor u).speed := by
    funext l
    change v u (.speed l) = _
    by_cases h : Active u
    · simp only [v,dif_pos h]
      exact (Classical.choose_spec (hOwner u h)).2.2.1 l
    · simp only [v,dif_neg h,zeroSlot]
  have hvZ (u : G) : (R.donor u).z = (A.donor u).z := by
    funext l j
    change v u (.third l j) = _
    by_cases h : Active u
    · simp only [v,dif_pos h]
      exact (Classical.choose_spec (hOwner u h)).2.2.2.1 l j
    · simp only [v,dif_neg h,zeroSlot]
  have hvA (u : G) : R.anchor u = A.anchor u := by
    change v u .anchor = _
    by_cases h : Active u
    · simp only [v,dif_pos h]
      exact (Classical.choose_spec (hOwner u h)).2.2.2.2.2.2.2
    · simp only [v,dif_neg h,zeroSlot]
  have hvY (u : G) (h : Active u) : (R.donor u).y = (A.donor u).y := by
    funext l j
    change cotypeMixedOwnerFrame2253 (v u) (star u) (e u) (Next x u) (Out x u) (Own x u) j l = _
    simp only [v,dif_pos h]
    exact (Classical.choose_spec (hOwner u h)).1 l j
  have hp' : NativePivotGuard0203 R g p SY SZ := by
    refine ⟨?_,?_,fun u => ?_,fun u l => ?_,fun u l => ?_⟩
    · unfold nativeYMarked0203
      rw [hvY g hg]
      exact hP.yTop
    · unfold nativeZUsed0203
      rw [hvZ g,hvZ p]
      exact hP.zTop
    · rw [hvS u]; exact hP.slopeDistinct u
    · rw [hvS u,hvA u]; exact hP.anchorOffBasic u l
    · rw [hvS u,hvA u]; exact hP.anchorOffStar u l
  have hZU : nativeZUsed0203 R g p = nativeZUsed0203 A g p := by
    unfold nativeZUsed0203
    rw [hvZ g,hvZ p]
  refine ⟨t,rfl,hZU,hp',fun u h => ?_⟩
  refine ⟨?_,?_,?_,?_,hvA u⟩
  · have hs := hvS u
    have hd := hvD u
    have hy := hvY u h
    have hz := hvZ u
    cases hR : R.donor u
    cases hA : A.donor u
    simp only [hR,hA] at hs hd hy hz
    subst_vars
    rfl
  · funext l b
    change v u (.w b l) = _
    simp only [v,dif_pos h]
    exact (Classical.choose_spec (hOwner u h)).2.2.2.2.1 l b
  · funext l b
    change (∑ k : W u,v u (.w b k) * v u (.wp k l)) = _
    simp only [v,dif_pos h]
    exact (Classical.choose_spec (hOwner u h)).2.2.2.2.2.1 l b
  · funext l b
    change (∑ k : W u,v u (.w b k) * v u (.wc k l)) = _
    simp only [v,dif_pos h]
    exact (Classical.choose_spec (hOwner u h)).2.2.2.2.2.2.1 l b

#print axioms x2_mixed_native_local_witness2253
end RectangularH3.X2
