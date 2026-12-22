import X2NativeProfileMatrix0245
import X2EligibleBasicAction1300
import X2NativePivotGuard0245
import X2ActualCountFibres0245
import X2GuardedRelativeRank0113
import X2NativeRadoConsume0245
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.X2
open MvPolynomial RectangularH3.Contact RectangularH3.X1
noncomputable section
variable {K G I₀ J₀ I J σ : Type*} [Field K] [Infinite K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype J]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [DecidableEq (rawBasic0134 (B:=B))]

/-- Rank genericity *on a constrained raw chart*. The actual matrices are
pulled back by substitution, not rebuilt with independent coefficient
variables. The chart closure premise asks to realize the original label
action back in this admissible domain; it cannot be replaced by ambient
affine genericity of W incidence. -/
theorem native_constrained_eligible_profile2113
    (origin : Coord0245 G I₀ J₀ B Q T W WP WC → MvPolynomial σ K)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (Guard : (σ→K)→Prop) (hG : Generic Guard)
    (roster : Finset (rawBasic0134 (B:=B)))
    (hInv : ∀ t, Guard t → ∀ π : ∀u,Equiv.Perm (B u),
      (∀ u b, (⟨u,b⟩ : rawBasic0134 (B:=B))∉roster → π u b=b) →
      ∃ t', Guard t' ∧ (fun l => eval t' (origin l)) =
        (fun l => eval t (origin l)) ∘ (nativeCoordPerm0203 π).symm)
    (hPhys : ∀ t,Guard t →
      NativePivotGuard0203 (decodeNative0203 ((fun l => eval t (origin l)))) g p SY SZ) :
    ∃ f : (G→ℕ)→ℕ, Generic (fun t =>
      ∃ ht : Guard t, ∀ s : Finset (rawBasic0134 (B:=B)), s⊆roster →
        literalAugProfile0245 (normalizedPhysicalRow0203
          (decodeNative0203 ((fun l => eval t (origin l)))) g p SY SZ (hPhys t ht))
          i j s = f (ownerCounts0113 Sigma.fst s)) := by
  classical
  let S := {s : Finset (rawBasic0134 (B:=B)) // s⊆roster}
  let counts (s : S) := ownerCounts0113 Sigma.fst s.val
  let M := fun s : S => (nativeProfileMatrix0245 (W:=W) (WP:=WP) (WC:=WC) g p i j SY SZ s.val).map (bind₁ origin)
  have hRead (t : σ→K) (ht : Guard t) (s : S) :
      ((M s).map (eval t)).rank =
        (normalizedFullFree0203 (decodeNative0203 ((fun l => eval t (origin l))))
          g p i j SY SZ (hPhys t ht) s.val).rank := by
    have he : (M s).map (eval t) =
        (nativeProfileMatrix0245 g p i j SY SZ s.val).map (eval ((fun l => eval t (origin l)))) := by
      ext r m
      exact eval₂Hom_bind₁ (RingHom.id K) t origin (nativeProfileMatrix0245 g p i j SY SZ s.val r m)
    rw [he]
    exact native_profile_rank_read0245 _ g p i j SY SZ (hPhys t ht)
      ((native_y_det_iff0245 _ g SY).mpr (hPhys t ht).yTop)
      ((native_z_det_iff0245 _ g p SZ).mpr (hPhys t ht).zTop) s.val
  have hCov (s s' : S) (he : counts s=counts s')
      (t : σ→K) (ht : Guard t) :
      ∃ t',Guard t' ∧ ((M s).map (eval t)).rank=((M s').map (eval t')).rank := by
    let R := decodeNative0203 ((fun l => eval t (origin l)))
    obtain ⟨π,hFix,hπ⟩ := actual_eligible_basic_action1300 roster s.val s'.val
      s.property s'.property he
    obtain ⟨t',ht',he'⟩ := hInv t ht π hFix
    have heR : decodeNative0203 ((fun l => eval t' (origin l)))=R.relabel π := by
      exact (congrArg decodeNative0203 he').trans (decode_native_coordinate_action0203 _ π)
    refine ⟨t',ht',?_⟩
    rw [hRead t ht s,hRead t' ht' s']
    have align (D D' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (e : D=D')
        (hD : NativePivotGuard0203 D g p SY SZ) (hD' : NativePivotGuard0203 D' g p SY SZ) :
        normalizedFullFree0203 D g p i j SY SZ hD s'.val =
          normalizedFullFree0203 D' g p i j SY SZ hD' s'.val := by
      subst D'
      rfl
    rw [align _ _ heR _ (native_pivot_guard_action0203 R g p SY SZ π (hPhys t ht))]
    rw [← hπ]
    exact (normalized_full_free_rank_orbit0203 R g p i j SY SZ (hPhys t ht) π s.val).symm
  let empty : S := ⟨∅,Finset.empty_subset _⟩
  obtain ⟨δ,heδ,hGen⟩ := generic_relative_rank_on_guard_0113 empty counts M Guard hG hCov
  let f (c : G → ℕ) : ℕ := if h : ∃ s : S, counts s=c then δ h.choose else 0
  have hf (s : S) : δ s=f (counts s) := by
    have h : ∃ x : S, counts x=counts s := ⟨s,rfl⟩
    simp only [f,dif_pos h]
    exact heδ s h.choose h.choose_spec.symm
  refine ⟨f,hGen.mono fun t h => ⟨h.1,fun s hs => ?_⟩⟩
  have hn := congrArg₂ Nat.sub (hRead t h.1 ⟨s,hs⟩).symm (hRead t h.1 empty).symm
  exact (hn.trans (h.2 ⟨s,hs⟩)).trans (hf ⟨s,hs⟩)

#print axioms native_constrained_eligible_profile2113
end
end RectangularH3.X2
