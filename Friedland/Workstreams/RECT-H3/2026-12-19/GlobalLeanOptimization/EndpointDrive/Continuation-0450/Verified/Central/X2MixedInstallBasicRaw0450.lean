import X2CotypeMixedNativeOrigin2253
import X2ActualBasicZInstall0245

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

/-- Literal realization of the selected Rado basic-z installation
back into the same original mixed polynomial ring. Every non-third
slot and all ambient coordinates are identical; this is not merely
an unrelated native record with matching row span. -/
theorem x2_mixed_install_basic_on_raw0450 [DecidableEq G]
    (star : ∀u,Option (Q u⊕T u)) (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
    (Next : (Ω→K)→∀u,Matrix I₀ (V₁ u) K)
    (Out : (Ω→K)→∀u,Matrix I₀ (V₂ u) K)
    (Own : (Ω→K)→∀u,Matrix I₀ (V₃ u) K)
    (t : Raw→K) (s : Finset (rawBasic0134 (B:=B))) (z : s→J₀→K) :
    let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t)
    ∃ t' : Raw→K,
      t' ∘ Sum.inl=t ∘ Sum.inl ∧
      decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t') =
        A.installBasicZ0245 s z := by
  intro A
  let A' := A.installBasicZ0245 s z
  let v (u : G) : Slots u→K
    | .third l j => (A'.donor u).z l j
    | k => t (.inr ⟨u,k⟩)
  let t' : Raw→K := Sum.elim (t ∘ Sum.inl) (fun q=>v q.1 q.2)
  exact ⟨t',rfl,rfl⟩

/-- Return the actual Rado choice to the original raw third slots, while
the normalized physical row is exactly the previous row with the desired
basic-z installation. The same two pivot banks and all cofactor fields
are unchanged. -/
theorem x2_mixed_install_normalized_basic_on_raw0450 [DecidableEq G]
    (star : ∀u,Option (Q u⊕T u)) (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
    (Next : (Ω→K)→∀u,Matrix I₀ (V₁ u) K)
    (Out : (Ω→K)→∀u,Matrix I₀ (V₂ u) K)
    (Own : (Ω→K)→∀u,Matrix I₀ (V₃ u) K)
    (t : Raw→K) (g p : G)
    (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (s : Finset (rawBasic0134 (B:=B))) (z : s→J→K)
    (hg : ∀ l : s,l.val.1≠g) (hp : ∀ l : s,l.val.1≠p) :
    let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t)
    ∀ h : NativePivotGuard0203 A g p SY SZ,
    ∃ t' : Raw→K,
      let A' := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t')
      t' ∘ Sum.inl=t ∘ Sum.inl ∧
      A'=A.installBasicZ0245 s (fun l=>SZ.symm (0,z l)) ∧
      ∃ h' : NativePivotGuard0203 A' g p SY SZ,
      normalizedPhysicalRow0203 A' g p SY SZ h'=
        (normalizedPhysicalRow0203 A g p SY SZ h).installBasicZ0245 s z := by
  classical
  intro A h
  let zz : s→J₀→K := fun l=>SZ.symm (0,z l)
  let A' := A.installBasicZ0245 s zz
  obtain ⟨t',ht,hA⟩ := x2_mixed_install_basic_on_raw0450 star e Next Out Own t s zz
  have h' := install_same_native_guard0245 A s zz g p SY SZ hg hp h
  let R := normalizedPhysicalRow0203 A g p SY SZ h
  let R' := normalizedPhysicalRow0203 A' g p SY SZ h'
  have eqZ : nativeZUsed0203 A' g p=nativeZUsed0203 A g p := by
    unfold nativeZUsed0203 A'
    rw [install_z_of_not_owner0245 A s zz g hg,install_z_of_not_owner0245 A s zz p hp]
  have qp : actualNormalizedQuot0203 SZ (nativeZUsed0203 A' g p) h'.zTop =
      actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) h.zTop := by
    have eqQ (L L' : ((F g⊕F p)→K)→ₗ[K](J₀→K)) (he : L=L')
        (hL : Function.Bijective (frameTop0203 SZ L)) (hL' : Function.Bijective (frameTop0203 SZ L')) :
        actualNormalizedQuot0203 SZ L hL=actualNormalizedQuot0203 SZ L' hL' := by subst L';rfl
    exact eqQ _ _ eqZ h'.zTop h.zTop
  have honto (l : s) : actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) h.zTop (zz l)=z l := by
    unfold actualNormalizedQuot0203 zz
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,SZ.apply_symm_apply]
    simp
  have hRecord : R'=R.installBasicZ0245 s z := by
    unfold R' R normalizedPhysicalRow0203
    rw [qp]
    simp only [A',X2RawReceiver0134.installBasicZ0245,LiteralDonor0134.project,Function.comp_apply]
    congr 1
    funext u
    congr 1
    funext l
    cases l with
    | inr e => rfl
    | inl b =>
      by_cases hb : (⟨u,b⟩ : rawBasic0134 (B:=B))∈s
      · simpa [hb] using honto ⟨⟨u,b⟩,hb⟩
      · simp [hb]
  refine ⟨t',ht,hA,?_⟩
  have hAlign (a a' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (he : a=a')
      (ha' : NativePivotGuard0203 a' g p SY SZ) :
      ∃ ha : NativePivotGuard0203 a g p SY SZ,
        normalizedPhysicalRow0203 a g p SY SZ ha=normalizedPhysicalRow0203 a' g p SY SZ ha' := by
    subst a'; exact ⟨ha',rfl⟩
  obtain ⟨htop,hRec⟩ := hAlign _ _ hA h'
  exact ⟨htop,hRec.trans hRecord⟩
#print axioms x2_mixed_install_basic_on_raw0450
#print axioms x2_mixed_install_normalized_basic_on_raw0450
end RectangularH3.X2
