import X2AugmentedRawRank0134
import X2NormalizedQuotient0203
import X2NativeQuotientGuard0203

namespace RectangularH3.X2

open scoped BigOperators

variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀ u,Fintype (B u)] [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)]

private theorem frame_family_orbit0203 {L V : Type*} [Fintype L]
    [AddCommGroup V] [Module K V] (f : L → V) (e : Equiv.Perm L) :
    Fintype.linearCombination K (f ∘ e.symm) =
      (Fintype.linearCombination K f).comp (coordRelabel (K:=K) e).symm.toLinearMap := by
  apply LinearMap.ext
  intro c
  change (∑ l,c l • f (e.symm l)) = ∑ l,c (e l) • f l
  rw [← Equiv.sum_comp e (fun l => c l • f (e.symm l))]
  simp only [Equiv.symm_apply_apply]

abbrev Site0203 (B Q T : G → Type*) (g : G) := B g ⊕ (Q g ⊕ T g)

def nativeYMarked0203 (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (g : G) :
    (Site0203 B Q T g → K) →ₗ[K] (I₀ → K) :=
  Fintype.linearCombination K (A.donor g).y

def nativeZUsed0203 (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (g prev : G) :
    ((Site0203 B Q T g ⊕ Site0203 B Q T prev) → K) →ₗ[K] (J₀ → K) :=
  Fintype.linearCombination K (Sum.elim (A.donor g).z (A.donor prev).z)

private theorem native_y_marked_frame_orbit0203
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (g : G)
    (π : ∀ u,Equiv.Perm (B u)) :
    nativeYMarked0203 (A.relabel π) g = (nativeYMarked0203 A g).comp
      (coordRelabel (K:=K) (ownerSitePerm0134 (E:=Q g ⊕ T g) (π g))).symm.toLinearMap :=
  frame_family_orbit0203 (A.donor g).y (ownerSitePerm0134 (π g))

private theorem native_z_used_frame_orbit0203
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (g prev : G)
    (π : ∀ u,Equiv.Perm (B u)) :
    nativeZUsed0203 (A.relabel π) g prev = (nativeZUsed0203 A g prev).comp
      (coordRelabel (K:=K) (Equiv.sumCongr (ownerSitePerm0134 (E:=Q g ⊕ T g) (π g))
        (ownerSitePerm0134 (E:=Q prev ⊕ T prev) (π prev)))).symm.toLinearMap := by
  let e := Equiv.sumCongr (ownerSitePerm0134 (E:=Q g ⊕ T g) (π g))
    (ownerSitePerm0134 (E:=Q prev ⊕ T prev) (π prev))
  have h : (Sum.elim (A.donor g).z (A.donor prev).z) ∘ e.symm =
      Sum.elim ((A.relabel π).donor g).z ((A.relabel π).donor prev).z := by
    funext l
    cases l <;> rfl
  unfold nativeZUsed0203
  rw [← h]
  exact frame_family_orbit0203 _ e

abbrev YTopSplit0203 (K : Type*) [Field K] (B Q T : G → Type*) (g : G) (I₀ I : Type*) :=
  (I₀ → K) ≃ₗ[K] (Site0203 B Q T g → K) × (I → K)

abbrev ZTopSplit0203 (K : Type*) [Field K] (B Q T : G → Type*) (g prev : G) (J₀ J : Type*) :=
  (J₀ → K) ≃ₗ[K] ((Site0203 B Q T g ⊕ Site0203 B Q T prev) → K) × (J → K)

structure NativePivotGuard0203 (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g prev : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g prev J₀ J) : Prop where
  yTop : Function.Bijective (frameTop0203 SY (nativeYMarked0203 A g))
  zTop : Function.Bijective (frameTop0203 SZ (nativeZUsed0203 A g prev))
  slopeDistinct : ∀ u, Function.Injective (A.donor u).slope
  anchorOffBasic : ∀ u (l : B u), (A.donor u).slope (.inl l)≠A.anchor u
  anchorOffStar : ∀ u (l : T u), (A.donor u).slope (.inr (.inr l))≠A.anchor u

noncomputable def normalizedPhysicalRow0203
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g prev : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (h : NativePivotGuard0203 A g prev SY SZ) : X2RawReceiver0134 K G I J B Q T W WP WC :=
  let P := actualNormalizedQuot0203 SY (nativeYMarked0203 A g) h.yTop
  let R := actualNormalizedQuot0203 SZ (nativeZUsed0203 A g prev) h.zTop
  ⟨fun u => (A.donor u).project P R, A.w, A.wp, A.wc, A.anchor⟩

/-- Normalized projectors discharge actual marked quotient conditions,
including full-column independence of the exact physical matrices. -/
theorem normalized_row_native_quot_guard0203
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g prev : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (h : NativePivotGuard0203 A g prev SY SZ) :
    NativeQuotGuard0203 (A.donor g) (A.donor prev)
      (actualNormalizedQuot0203 SY (nativeYMarked0203 A g) h.yTop)
      (actualNormalizedQuot0203 SZ (nativeZUsed0203 A g prev) h.zTop) := by
  refine ⟨actual_normalized_quot_onto0203 _ _ _,actual_normalized_quot_onto0203 _ _ _,
    ?_,?_,?_,?_⟩
  · apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro x y he
    exact h.yTop.injective (congrArg (fun u => (SY u).1) he)
  · apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro x y he
    exact h.zTop.injective (congrArg (fun u => (SZ u).1) he)
  · rw [actual_normalized_quot_ker0203,nativeYMarked0203,Fintype.range_linearCombination]
  · rw [actual_normalized_quot_ker0203,nativeZUsed0203,Fintype.range_linearCombination,← Submodule.span_union]
    congr 1
    ext x
    constructor
    · rintro ⟨l,rfl⟩
      cases l with
      | inl v => exact .inl ⟨v,rfl⟩
      | inr v => exact .inr ⟨v,rfl⟩
    · rintro (⟨l,rfl⟩|⟨l,rfl⟩)
      · exact ⟨Sum.inl l,rfl⟩
      · exact ⟨Sum.inr l,rfl⟩

theorem native_pivot_guard_action0203
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g prev : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (π : ∀ u,Equiv.Perm (B u)) (h : NativePivotGuard0203 A g prev SY SZ) :
    NativePivotGuard0203 (A.relabel π) g prev SY SZ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [native_y_marked_frame_orbit0203]
    exact actual_pivot_guard_orbit0203 SY (nativeYMarked0203 A g) _ h.yTop
  · rw [native_z_used_frame_orbit0203]
    exact actual_pivot_guard_orbit0203 SZ (nativeZUsed0203 A g prev) _ h.zTop
  · intro u
    exact (h.slopeDistinct u).comp (ownerSitePerm0134 (E:=Q u ⊕ T u) (π u)).symm.injective
  · intro u l
    exact h.anchorOffBasic u ((π u).symm l)
  · intro u l
    exact h.anchorOffStar u l

/-- Change only the literal frame equality; the pivot proofs themselves
are proof-irrelevant. -/
private theorem actual_frame_congr0203 {V A T' F' : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A]
    [AddCommGroup T'] [Module K T'] [AddCommGroup F'] [Module K F']
    (S : V ≃ₗ[K] A × T') (L L' : F' →ₗ[K] V) (he : L=L')
    (h : Function.Bijective (frameTop0203 S L))
    (h' : Function.Bijective (frameTop0203 S L')) :
    actualNormalizedQuot0203 S L h=actualNormalizedQuot0203 S L' h' := by
  subst L'
  rfl

/-- Moving original marks first and then forming both normalized
quotients gives exactly the relabeled projected row, not merely some
isomorphic receiver. This equality keeps all original W/W′ factors,
anchors and stored third directions on the same record. -/
theorem normalized_physical_row_orbit0203
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g prev : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (π : ∀ u,Equiv.Perm (B u)) (h : NativePivotGuard0203 A g prev SY SZ) :
    normalizedPhysicalRow0203 (A.relabel π) g prev SY SZ
        (native_pivot_guard_action0203 A g prev SY SZ π h) =
      (normalizedPhysicalRow0203 A g prev SY SZ h).relabel π := by
  have hY :
      actualNormalizedQuot0203 SY (nativeYMarked0203 (A.relabel π) g)
        (native_pivot_guard_action0203 A g prev SY SZ π h).yTop =
      actualNormalizedQuot0203 SY (nativeYMarked0203 A g) h.yTop := by
    have E := native_y_marked_frame_orbit0203 A g π
    have H := actual_normalized_quot_orbit0203 SY (nativeYMarked0203 A g)
      (coordRelabel (K:=K) (ownerSitePerm0134 (E:=Q g ⊕ T g) (π g))) h.yTop
    exact (actual_frame_congr0203 SY _ _ E _ _).trans H
  have hZ :
      actualNormalizedQuot0203 SZ (nativeZUsed0203 (A.relabel π) g prev)
        (native_pivot_guard_action0203 A g prev SY SZ π h).zTop =
      actualNormalizedQuot0203 SZ (nativeZUsed0203 A g prev) h.zTop := by
    have E := native_z_used_frame_orbit0203 A g prev π
    have H := actual_normalized_quot_orbit0203 SZ (nativeZUsed0203 A g prev)
      (coordRelabel (K:=K) (Equiv.sumCongr (ownerSitePerm0134 (E:=Q g ⊕ T g) (π g))
        (ownerSitePerm0134 (E:=Q prev ⊕ T prev) (π prev)))) h.zTop
    exact (actual_frame_congr0203 SZ _ _ E _ _).trans H
  unfold normalizedPhysicalRow0203
  rw [hY,hZ]
  rfl

#print axioms normalized_row_native_quot_guard0203
#print axioms native_pivot_guard_action0203
#print axioms normalized_physical_row_orbit0203

end RectangularH3.X2
