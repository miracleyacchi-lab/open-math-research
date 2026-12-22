import X2CotypeNeighborQuot1702
import X2CotypeOriginalThirdSeed1702
import X2SamePhysicalNativeSeed1521
import X2NativeKernelFrame0203

namespace RectangularH3.X2
open Matrix LinearMap Module

variable {G J₀ J : Type} [DecidableEq G] [DecidableEq J₀]
variable {B Q T W WP WC : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable {b r : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "U" => (fun (x : CotypeCoord1352 G b m → ℂ) u =>
  LinearMap.range (Matrix.mulVecLin (cotypeOwnerEval1352 x u)))

/-- Encode precisely the single original y table supplied by (77). The
third-bank initializer is reserved for this guard seed; it does not
replace the third factors of a separately chosen H0 witness. -/
noncomputable def x2RetainedNativeRecord1818
    (site : (Σu,F u) ↪ Fin r) (y : Fin r → Fin b → ℂ)
    (s d : ∀u,F u → ℂ) (z : ∀u,F u → J₀ → ℂ) (anchor : G → ℂ)
    (w : ∀u,W u → B u → ℂ) (wp : ∀u,WP u → B u → ℂ)
    (wc : ∀u,WC u → B u → ℂ)
    (g p : G) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J) :
    X2RawReceiver0134 ℂ G (Fin b) J₀ B Q T W WP WC :=
  cotypeOriginalThirdSeed1702
    ⟨fun u => ⟨s u,d u,fun l => y (site ⟨u,l⟩),z u⟩,w,wp,wc,anchor⟩ g p eZ

theorem x2_retained_native_record1818
    (x : CotypeCoord1352 G b m → ℂ)
    (site : (Σu,F u) ↪ Fin r) (y : Fin r → Fin b → ℂ)
    (s d : ∀u,F u → ℂ) (z : ∀u,F u → J₀ → ℂ) (anchor : G → ℂ)
    (w : ∀u,W u → B u → ℂ) (wp : ∀u,WP u → B u → ℂ)
    (wc : ∀u,WC u → B u → ℂ)
    (g p : G) (hgp : g ≠ p) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
    (L : ∀u,(F u → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (hy : ∀u,Fintype.linearCombination ℂ (fun l => y (site ⟨u,l⟩)) = L u)
    (hL : Function.Injective (L g)) (hRan : (L g).range = U x g)
    (hU : finrank ℂ (U x g) = m g)
    (hs : ∀u,Function.Injective (s u))
    (hb : ∀u (i : B u),s u (.inl i) ≠ anchor u)
    (ht : ∀u (i : T u),s u (.inr (.inr i)) ≠ anchor u) :
    let A := x2RetainedNativeRecord1818 site y s d z anchor w wp wc g p eZ
    (∀u,nativeFullY0203 (A.donor u) = L u) ∧
      ∃ (SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (b-m g)))
        (hGuard : NativePivotGuard0203 A g p SY (cotypeOriginalThirdSplit1702 g p eZ)),
        actualNormalizedQuot0203 SY (nativeYMarked0203 A g) hGuard.yTop =
          cotypeNeighborQuot1702 x g := by
  intro A
  have hY (u : G) : nativeYMarked0203 A u = L u := hy u
  have hFull (u : G) : nativeFullY0203 (A.donor u) = L u := by
    rw [← hY u]
    apply LinearMap.ext
    intro v
    funext i
    change (∑ l : F u, (A.donor u).y l i * v l) =
      ((Fintype.linearCombination ℂ (A.donor u).y) v) i
    simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  let A₀ : X2RawReceiver0134 ℂ G (Fin b) J₀ B Q T W WP WC :=
    ⟨fun u => ⟨s u,d u,fun l => y (site ⟨u,l⟩),z u⟩,w,wp,wc,anchor⟩
  have hz := (cotype_original_third_seed1702 A₀ g p hgp eZ).1
  have hZ : Function.Bijective
      (frameTop0203 (cotypeOriginalThirdSplit1702 g p eZ) (nativeZUsed0203 A g p)) := hz
  let P := cotypeNeighborQuot1702 x g
  have hq := cotype_neighbor_quot1702 x g hU
  have hPk : P.ker = (nativeYMarked0203 A g).range := (hq.1.trans hRan.symm).trans (congrArg LinearMap.range (hY g).symm)
  have hYi : Function.Injective (nativeYMarked0203 A g) := (hY g).symm ▸ hL
  obtain ⟨SY,hTop,hPy⟩ := x2_actual_receiver_quot_read1521 _ P hYi hq.2 hPk
  exact ⟨hFull,SY,⟨hTop,hZ,hs,hb,ht⟩,hPy⟩

#print axioms x2_retained_native_record1818
end RectangularH3.X2
