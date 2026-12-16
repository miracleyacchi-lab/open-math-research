import PacketCore
import PacketMixedSuppression

namespace RectangularH3.Packet
open Filter Topology
noncomputable section
variable {a b c r : ℕ} {J : Type*} [Fintype J]
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → ℕ) (E V : ListOf r a)

/-- One common slope regularization acts on both filled and plain rows. -/
def mixedCore : Submodule ℂ (Ambient a b c) :=
  limitRows (fun ρ => mixedStage x f V (coreVel h E ρ) y z (coreSlope h ρ) d)

theorem extract_mixed_plain (hh : Function.Injective h) (i : Fin r) (j : J → Fin r)
    (ho : ∀ l, x (j l) = x i) (hf : ∀ l, f (j l) = f i)
    (w : J → ℂ)
    (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (hV : ∀ l, d (j l) = d i → V (j l) = V i)
    (q : J) (hq : j q ≠ i) (hd : d (j q) = d i) (hwq : w q = 1)
    (hz : ∀ l, l ≠ q → j l ≠ i → w l ≠ 0 → d (j l) = d i → h (j q) < h (j l)) :
    output y z h E i (j q) ∈ mixedCore x y z f d h E V := by
  classical
  let t := h (j q)
  let sec := fun (l : J) (ρ : ℂ) => normalized (h i) t ρ • w l •
    innerDrift y z (coreSlope h ρ) (coreVel h E ρ) d i (j l)
  let goal := fun l => if l = q then output y z h E i (j q) else 0
  have hl (l : J) : Tendsto (sec l) (𝓝[≠] 0) (𝓝 (goal l)) := by
    by_cases he : l = q
    · subst l
      simp only [sec,goal,if_true,hwq,one_smul]
      exact actual_leader y z d h E i _ hd (hh.ne (Ne.symm hq))
    rw [show goal l = 0 from if_neg he]
    by_cases hj : j l = i
    · simp only [sec,hj,innerDrift,if_true,drift,sub_self,inv_zero,zero_smul,smul_zero]
      exact tendsto_const_nhds
    exact actual_later y z d h E i _ _ (hh.ne (Ne.symm hj)) _ (hz l he hj)
  have hs : Tendsto (fun ρ => ∑ l, sec l ρ) (𝓝[≠] 0) (𝓝 (∑ l, goal l)) :=
    tendsto_finsetSum _ fun l _ => hl l
  have he : (∑ l, goal l) = output y z h E i (j q) := by simp [goal]
  rw [he] at hs
  refine ⟨_,hs,?_⟩
  refine (usable_slopes h hh (fun _ => i) j).mono fun ρ hu => ?_
  let p : Plan J x f (coreSlope h ρ) := ⟨fun _ => i,j,ho,hf,hu⟩
  have hzero : innerMap x y z f (coreSlope h ρ) V d p w = 0 := by
    change (∑ l, w l • innerDrift y z (coreSlope h ρ) V d i (j l)) = 0
    apply Finset.sum_eq_zero
    intro l _
    by_cases hd' : d (j l) = d i
    · have hz : box (0 : Coords a) (y (j l)) (z i) = 0 := by
        funext p
        simp [box]
      simp [innerDrift,hd',drift,hV l hd',hz]
    · simp [innerDrift,hd']
  have hp := mixed_plain x f V (coreVel h E ρ) y z (coreSlope h ρ) d p w hw hzero
  have hp' := (mixedStage x f V (coreVel h E ρ) y z (coreSlope h ρ) d).smul_mem
    (normalized (h i) t ρ) hp
  unfold sec
  rw [← Finset.smul_sum]
  exact hp'

theorem grid_of_mixed_core (ht : mixedCore x y z f d h E V = ⊤) :
    GridSpan a b c r := by
  obtain ⟨ρ,_,hρ⟩ := exists_top ht
  exact grid_of_mixed x f V (coreVel h E ρ) y z (coreSlope h ρ) d hρ

/-- Filled edges isolated at every nearby slope parameter remain true
tangent rows while the plain edges are resolved at the last limit. -/
theorem retain_filled (L : Ambient a b c)
    (hL : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ),
      ∃ p : Plan J x f (coreSlope h ρ), ∃ w : J → ℂ, ∃ α : ℂ, α ≠ 0 ∧
        w ∈ charges x y z f (coreSlope h ρ) p ∧
        innerMap x y z f (coreSlope h ρ) V d p w = α • L) :
    L ∈ mixedCore x y z f d h E V := by
  refine ⟨fun _ => L,tendsto_const_nhds,?_⟩
  filter_upwards [hL] with ρ hm
  obtain ⟨p,w,α,hα,hw,he⟩ := hm
  have h₁ := mixed_filled x f V (coreVel h E ρ) y z (coreSlope h ρ) d p w hw
  rw [he] at h₁
  have h₂ := (mixedStage x f V (coreVel h E ρ) y z (coreSlope h ρ) d).smul_mem α⁻¹ h₁
  rwa [inv_smul_smul₀ hα] at h₂

#print axioms extract_mixed_plain
#print axioms retain_filled
#print axioms grid_of_mixed_core
end
end RectangularH3.Packet
