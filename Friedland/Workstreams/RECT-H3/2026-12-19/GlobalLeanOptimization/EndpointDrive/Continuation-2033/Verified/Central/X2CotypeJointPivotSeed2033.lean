import X2CotypeJointYSeed2033
import X2ActualWitnessTopSplit1949

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule RectangularH3.Contact

variable {G J₀ : Type} {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)] [∀u,Fintype (D u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))

/-- Derive the protected pivots after completing real target heads.
Use the same initialized third columns and original scalar labels, and
choose one split valid also for the supplied concrete Hall g-frames. -/
theorem x2_cotype_joint_pivot_seed2033 [Fintype G]
    {J L : Type} [Fintype L]
    (next out : G → G) (star : ∀u,Q u ⊕ T u)
    (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
    (hc : ∀u,Fintype.card (F u) = m u)
    (ha : ∀u,Fintype.card (A u) = m u + m (next u) - b)
    (ho : ∀u,Fintype.card (D u ⊕ OC u) = m u + m (out u) - b)
    (hm : ∀u,m u ≤ b)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (hout : ∀u,u ≠ out u) (hno : ∀u,next u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (g p : G)
    (SZ : ZTopSplit0203 ℂ B Q T g p J₀ J)
    (Y : L → (F g → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (hY : ∀ l,Function.Injective (Y l))
    (q₀ : Ω ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀
      (A u) (D u) (OC u) (EC u) (C u) UType[u,next u] UType[u,out u] (Fin (m u))) → ℂ) :
    let Own := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let NB := fun (x : Ω → ℂ) u => (cotypeUniversalIntersection1352 (Own u) (Own (next u))).map (eval x)
    let OB := fun (x : Ω → ℂ) u => (cotypeUniversalIntersection1352 (Own u) (Own (out u))).map (eval x)
    let MB := fun (x : Ω → ℂ) u => (Own u).map (eval x)
    let Rec := fun t => decodeNative0203 (x2CotypeNativeChart1444 (J₀:=J₀) (WC:=C) star e NB OB MB t)
    (∀u,(cotypeOwnerSource1444 (fun j => q₀ (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0) →
    (∀u,Function.Injective ((Rec q₀).donor u).slope) →
    (∀u (l : B u),((Rec q₀).donor u).slope (.inl l) ≠ (Rec q₀).anchor u) →
    (∀u (l : T u),((Rec q₀).donor u).slope (.inr (.inr l)) ≠ (Rec q₀).anchor u) →
    Function.Bijective (frameTop0203 SZ (nativeZUsed0203 (Rec q₀) g p)) →
    ∃ (SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (b-m g))), ∃ t,
      (∀u,(cotypeOwnerSource1444 (fun j => t (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0) ∧
      NativePivotGuard0203 (Rec t) g p SY SZ ∧
      ∀ l,Function.Bijective (frameTop0203 SY (Y l)) := by
  classical
  intro Own NB OB MB Rec hS hSlope hA hB hZ
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨t,hI,hs,hz,hAnc,hSrc⟩ := x2_cotype_joint_y_seed2033
    next out star e hc ha ho hm hPair hn hout hno hTriple q₀ hS
  have hFull : nativeYMarked0203 (Rec t) g = nativeFullY0203 ((Rec t).donor g) := by
    apply LinearMap.ext
    intro v
    funext r
    simp only [nativeYMarked0203,nativeFullY0203,Fintype.linearCombination_apply,
      Matrix.mulVecLin_apply,Matrix.mulVec, dotProduct,Matrix.of_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  let Bnk : Option L → (F g → ℂ) →ₗ[ℂ] (Fin b → ℂ) := fun l =>
    l.elim (nativeYMarked0203 (Rec t) g) Y
  have hBnk (l : Option L) : Function.Injective (Bnk l) := by
    cases l with
    | none =>
      change Function.Injective (nativeYMarked0203 (Rec t) g)
      rw [hFull]
      exact hI g
    | some l => exact hY l
  have hDim : finrank ℂ (Fin b → ℂ) = finrank ℂ (F g → ℂ) + finrank ℂ (Fin (b-m g) → ℂ) := by
    rw [Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,hc g,Module.finrank_fin_fun]
    have h := hm g
    omega
  obtain ⟨SY,hTop⟩ := actual_witness_top_split1858 Bnk none hBnk hDim
  have hsl (u : G) : ((Rec t).donor u).slope = ((Rec q₀).donor u).slope := funext (hs u)
  have hZ' (u : G) : ((Rec t).donor u).z = ((Rec q₀).donor u).z := funext (fun l => funext (hz u l))
  have ha' (u : G) : (Rec t).anchor u = (Rec q₀).anchor u := hAnc u
  refine ⟨SY,t,fun u => ?_,⟨hTop none,?_,fun u => ?_,fun u l => ?_,fun u l => ?_⟩,fun l => hTop (.some l)⟩
  · rw [hSrc]
    exact hS u
  · unfold nativeZUsed0203
    rw [hZ' g,hZ' p]
    exact hZ
  · rw [hsl u]
    exact hSlope u
  · rw [hsl u,ha' u]
    exact hA u l
  · rw [hsl u,ha' u]
    exact hB u l

#print axioms x2_cotype_joint_pivot_seed2033
end RectangularH3.X2
