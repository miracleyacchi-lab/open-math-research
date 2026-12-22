import X2CotypeActualNativeChart1444
import X2CotypeOriginalThirdSeed1702

namespace RectangularH3.X2
open Matrix LinearMap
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

/-- At the fixed ambient/physical chart point, write the original g/p third
pivot and lift the already chosen quotient z tables on the other owners.
No non-third slot, and hence no g or i/j physical frame, can change. -/
theorem x2_receiver_third_on_raw0143 [DecidableEq G] [DecidableEq J₀]
    (star : ∀u,Q u ⊕ T u) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : (Ω → K) → ∀u,Matrix I₀ (V₁ u) K)
    (Out : (Ω → K) → ∀u,Matrix I₀ (V₂ u) K)
    (Own : (Ω → K) → ∀u,Matrix I₀ (V₃ u) K)
    (t : Raw → K) (g p : G) (hgp : g ≠ p)
    (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J) (z : ∀u,F u→J→K) :
    let R := decodeNative0203 (x2CotypeNativeChart1444 star e Next Out Own t)
    let SZ := cotypeOriginalThirdSplit1702 (K:=K) g p eZ
    ∃ t' : Raw → K,
      let A := decodeNative0203 (x2CotypeNativeChart1444 star e Next Out Own t')
      t' ∘ Sum.inl = t ∘ Sum.inl ∧
      (∀ u, cotypeOwnerSource1444 (fun l => t' (.inr ⟨u,l⟩)) (star u) (e u) =
        cotypeOwnerSource1444 (fun l => t (.inr ⟨u,l⟩)) (star u) (e u)) ∧
      (∀u, (A.donor u).y=(R.donor u).y ∧ (A.donor u).slope=(R.donor u).slope ∧
        (A.donor u).speed=(R.donor u).speed ∧ A.w u=R.w u ∧ A.wp u=R.wp u ∧
        A.wc u=R.wc u ∧ A.anchor u=R.anchor u) ∧
      ∃ hz : Function.Bijective (frameTop0203 SZ (nativeZUsed0203 A g p)),
        ∀ u, u ≠ g → u ≠ p → ∀ l,
          actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) hz ((A.donor u).z l) = z u l := by
  intro R SZ
  let R₀ : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC :=
    { R with donor := fun u => { R.donor u with z := fun l => SZ.symm (0,z u l) } }
  let R₁ := cotypeOriginalThirdSeed1702 R₀ g p eZ
  let v (u : G) : Slots u → K
    | .third l j => (R₁.donor u).z l j
    | k => t (.inr ⟨u,k⟩)
  let t' : Raw → K := Sum.elim (t ∘ Sum.inl) (fun q => v q.1 q.2)
  let A := decodeNative0203 (x2CotypeNativeChart1444 star e Next Out Own t')
  have hZ (u : G) : (A.donor u).z = (R₁.donor u).z := rfl
  have hUsed : nativeZUsed0203 A g p = nativeZUsed0203 R₁ g p := by
    unfold nativeZUsed0203
    rw [hZ g,hZ p]
  obtain ⟨hTop,_,hoff⟩ := cotype_original_third_seed1702 R₀ g p hgp eZ
  have hTop' : Function.Bijective (frameTop0203 SZ (nativeZUsed0203 A g p)) := by
    rw [hUsed]
    exact hTop
  refine ⟨t',rfl,fun u=>rfl,fun u=>⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hTop',?_⟩
  intro u hg hp l
  rw [hZ u,hoff u hg hp]
  change actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) hTop' (SZ.symm (0,z u l)) = _
  unfold actualNormalizedQuot0203
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,SZ.apply_symm_apply]
  simp

#print axioms x2_receiver_third_on_raw0143
end RectangularH3.X2
