import X2NativeProfileMatrix0245
import X2NativePivotGuard0245
import X2ActualCountFibres0245
import X2NativeFullFreeGeneric0203
import X2NativeRadoConsume0245

namespace RectangularH3.X2
open MvPolynomial RectangularH3.Contact RectangularH3.X1
noncomputable section
variable {K G I₀ J₀ I J : Type*} [Field K] [Infinite K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype J]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [DecidableEq (rawBasic0134 (B:=B))]

/-- Same-raw polynomial matrices actually supply the X.2 guarded profile
input. The genuine admissible-domain incidence and invariance are separate
parameters; this result does not replace them by free coefficient choices. -/
theorem actual_named_profile_on_admissible_guard0245
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (Guard : (Coord0245 G I₀ J₀ B Q T W WP WC→K)→Prop) (hG : Generic Guard)
    (hInv : ∀ x,Guard x → ∀ π : ∀u,Equiv.Perm (B u),
      Guard (x ∘ (nativeCoordPerm0203 π).symm))
    (hPhys : ∀ x,Guard x → NativePivotGuard0203 (decodeNative0203 x) g p SY SZ) :
    ∃ f : (G→ℕ)→ℤ, Generic (fun x =>
      ∃ hx : Guard x, ∀ s : Finset (rawBasic0134 (B:=B)),
        (literalAugProfile0245 (normalizedPhysicalRow0203 (decodeNative0203 x) g p SY SZ (hPhys x hx))
          i j s : ℤ) = f (ownerCounts0113 Sigma.fst s)) := by
  let S := Finset (rawBasic0134 (B:=B))
  let sels : S → ∀u,Finset (B u) := actualBasicFibre0245
  let M := fun s : S => nativeProfileMatrix0245 g p i j SY SZ (packBasicSelections0203 (sels s))
  have hRead (x : Coord0245 G I₀ J₀ B Q T W WP WC→K) (hx : Guard x) (s : S) :
      ((M s).map (eval x)).rank =
        (normalizedFullFree0203 (decodeNative0203 x) g p i j SY SZ (hPhys x hx)
          (packBasicSelections0203 (sels s))).rank :=
    native_profile_rank_read0245 x g p i j SY SZ (hPhys x hx)
      ((native_y_det_iff0245 x g SY).mpr (hPhys x hx).yTop)
      ((native_z_det_iff0245 x g p SZ).mpr (hPhys x hx).zTop) _
  obtain ⟨δ,he,hGen⟩ := native_whole_free_generic_profile0203 g p i j SY SZ sels (∅:S) M
    Guard hG hInv hPhys hRead
  have he' (s t : S) (hst : ownerCounts0113 Sigma.fst s=ownerCounts0113 Sigma.fst t) : δ s=δ t := by
    apply he
    funext u
    simpa only [sels,card_actual_basic_fibre0245] using congrFun hst u
  obtain ⟨f,hf⟩ := signed_count_function_of_fibres0245 δ he'
  refine ⟨f,hGen.mono fun x h => ?_⟩
  refine ⟨h.1,fun s => ?_⟩
  have hs := h.2 s
  rw [hRead x h.1 s, hRead x h.1 (∅:S)] at hs
  simp only [sels,pack_actual_basic_fibres0245] at hs
  exact (congrArg Int.ofNat hs).trans (hf s)

#print axioms actual_named_profile_on_admissible_guard0245
end
end RectangularH3.X2
