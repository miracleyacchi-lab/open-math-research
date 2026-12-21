import X2NativeProfileMatrix0245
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

/-- Evaluate the same coordinate chart used for W/W′/WC and the physical
markers. This is not an assertion that incidence is open in the ambient
independently assigned coefficient coordinates. -/
def nativeChartPoint0245
    (origin : Coord0245 G I₀ J₀ B Q T W WP WC → MvPolynomial σ K)
    (t : σ→K) : Coord0245 G I₀ J₀ B Q T W WP WC→K :=
  fun l => eval t (origin l)

/-- Rank genericity *on a constrained raw chart*. The actual matrices are
pulled back by substitution, not rebuilt with independent coefficient
variables. The chart closure premise asks to realize the original label
action back in this admissible domain; it cannot be replaced by ambient
affine genericity of W incidence. -/
theorem native_constrained_chart_profile0245
    (origin : Coord0245 G I₀ J₀ B Q T W WP WC → MvPolynomial σ K)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (Guard : (σ→K)→Prop) (hG : Generic Guard)
    (hInv : ∀ t, Guard t → ∀ π : ∀u,Equiv.Perm (B u),
      ∃ t', Guard t' ∧ nativeChartPoint0245 origin t' =
        nativeChartPoint0245 origin t ∘ (nativeCoordPerm0203 π).symm)
    (hPhys : ∀ t,Guard t →
      NativePivotGuard0203 (decodeNative0203 (nativeChartPoint0245 origin t)) g p SY SZ) :
    ∃ f : (G→ℕ)→ℤ, Generic (fun t =>
      ∃ ht : Guard t, ∀ s : Finset (rawBasic0134 (B:=B)),
        (literalAugProfile0245 (normalizedPhysicalRow0203
          (decodeNative0203 (nativeChartPoint0245 origin t)) g p SY SZ (hPhys t ht))
          i j s : ℤ) = f (ownerCounts0113 Sigma.fst s)) := by
  let S := Finset (rawBasic0134 (B:=B))
  let M := fun s : S => (nativeProfileMatrix0245 (W:=W) (WP:=WP) (WC:=WC) g p i j SY SZ s).map (bind₁ origin)
  have hRead (t : σ→K) (ht : Guard t) (s : S) :
      ((M s).map (eval t)).rank =
        (normalizedFullFree0203 (decodeNative0203 (nativeChartPoint0245 origin t))
          g p i j SY SZ (hPhys t ht) s).rank := by
    have he : (M s).map (eval t) =
        (nativeProfileMatrix0245 g p i j SY SZ s).map (eval (nativeChartPoint0245 origin t)) := by
      ext r m
      exact eval₂Hom_bind₁ (RingHom.id K) t origin (nativeProfileMatrix0245 g p i j SY SZ s r m)
    rw [he]
    exact native_profile_rank_read0245 _ g p i j SY SZ (hPhys t ht)
      ((native_y_det_iff0245 _ g SY).mpr (hPhys t ht).yTop)
      ((native_z_det_iff0245 _ g p SZ).mpr (hPhys t ht).zTop) s
  have hCov (s s' : S) (he : ownerCounts0113 Sigma.fst s=ownerCounts0113 Sigma.fst s')
      (t : σ→K) (ht : Guard t) :
      ∃ t',Guard t' ∧ ((M s).map (eval t)).rank=((M s').map (eval t')).rank := by
    let R := decodeNative0203 (nativeChartPoint0245 origin t)
    have hc (u : G) : (actualBasicFibre0245 s u).card=(actualBasicFibre0245 s' u).card := by
      simp only [card_actual_basic_fibre0245,congrFun he u]
    obtain ⟨π,hπ⟩ := normalized_full_free_same_counts0203 R g p i j SY SZ (hPhys t ht)
      (actualBasicFibre0245 s) (actualBasicFibre0245 s') hc
    obtain ⟨t',ht',he'⟩ := hInv t ht π
    have heR : decodeNative0203 (nativeChartPoint0245 origin t')=R.relabel π := by
      exact (congrArg decodeNative0203 he').trans (decode_native_coordinate_action0203 _ π)
    refine ⟨t',ht',?_⟩
    rw [hRead t ht s,hRead t' ht' s']
    have align (D D' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (e : D=D')
        (hD : NativePivotGuard0203 D g p SY SZ) (hD' : NativePivotGuard0203 D' g p SY SZ) :
        normalizedFullFree0203 D g p i j SY SZ hD s' =
          normalizedFullFree0203 D' g p i j SY SZ hD' s' := by
      subst D'
      rfl
    rw [align _ _ heR _ (native_pivot_guard_action0203 R g p SY SZ π (hPhys t ht))]
    first | exact hπ.symm | simpa only [pack_actual_basic_fibres0245] using hπ.symm
  obtain ⟨δ,heδ,hGen⟩ := generic_relative_rank_on_guard_0113 (∅:S)
    (ownerCounts0113 Sigma.fst) M Guard hG hCov
  obtain ⟨f,hf⟩ := signed_count_function_of_fibres0245 δ heδ
  refine ⟨f,hGen.mono fun t h => ⟨h.1,fun s => ?_⟩⟩
  have hn := congrArg₂ Nat.sub (hRead t h.1 s).symm (hRead t h.1 (∅:S)).symm
  exact (congrArg Int.ofNat (hn.trans (h.2 s))).trans (hf s)

#print axioms native_constrained_chart_profile0245
end
end RectangularH3.X2
