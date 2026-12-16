import PacketDifference
import PacketCharges

/-!
# Actual plain core rows in a common four-stage limit

The normalization is allowed to depend on the requested row. All rows
use exactly one family of tangent subspaces, with common ρ, η, θ, δ.
Neither a private choice of labels per slot nor a derivative surrogate
is used. A pivot sum in the actual ordinary space suffices.
-/
namespace RectangularH3.Packet

open Filter Topology

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → ℕ) (E : ListOf r a)

def coreSlope (ρ : ℂ) : Fin r → ℂ := fun i => slopeAt (h i) ρ
def coreVel (ρ : ℂ) : ListOf r a := fun i => ρ^(h i) • E i

def coreSpace : Submodule ℂ (Ambient a b c) :=
  limitRows fun ρ => separated x y z f (coreSlope h ρ) (coreVel h E ρ) d

def output (i j : Fin r) : Ambient a b c :=
  box (if h i < h j then E i else E j) (y j) (z i)

theorem actual_inner (i j : Fin r) (hd : d j = d i) (ρ : ℂ) :
    innerDrift y z (coreSlope h ρ) (coreVel h E ρ) d i j =
      divided (h i) (h j) (box (E i) (y j) (z i)) (box (E j) (y j) (z i)) ρ := by
  rw [innerDrift,if_pos hd,drift,box_sub,coreVel,coreVel,box_smul,box_smul]
  rfl

theorem actual_leader (i j : Fin r) (hd : d j = d i) (hv : h i ≠ h j) :
    Tendsto (fun ρ => normalized (h i) (h j) ρ •
      innerDrift y z (coreSlope h ρ) (coreVel h E ρ) d i j)
      (𝓝[≠] 0) (𝓝 (output y z h E i j)) := by
  simp_rw [actual_inner y z d h E i j hd]
  unfold output
  rw [apply_ite (fun X => box X (y j) (z i))]
  exact norm_limit hv _ _

theorem actual_later (i j : Fin r) (t : ℕ) (hv : h i ≠ h j)
    (w : ℂ) (hw : w ≠ 0 → d j = d i → t < h j) :
    Tendsto (fun ρ => normalized (h i) t ρ •
      w • innerDrift y z (coreSlope h ρ) (coreVel h E ρ) d i j)
      (𝓝[≠] 0) (𝓝 0) := by
  classical
  by_cases hn : w = 0
  · simp only [hn,zero_smul,smul_zero]
    exact tendsto_const_nhds
  by_cases hd : d j = d i
  · simp_rw [actual_inner y z d h E i j hd,smul_comm (normalized _ _ _) w]
    have hl := (later_zero (hw hn hd) hv
      (box (E i) (y j) (z i)) (box (E j) (y j) (z i))).const_smul w
    simpa only [smul_zero] using hl
  simp only [innerDrift,if_neg hd,smul_zero]
  exact tendsto_const_nhds

theorem usable_slopes (hh : Function.Injective h) (i j : J → Fin r) :
    ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ q, j q = i q ∨ coreSlope h ρ (j q) ≠ coreSlope h ρ (i q) := by
  refine eventually_all.mpr fun q => ?_
  by_cases he : j q = i q
  · exact Eventually.of_forall fun _ => .inl he
  exact (slope_separated (hh.ne he)).mono fun _ ht => .inr ht

/-- The entire original front persists through core specialization. -/
theorem front_core (hh : Function.Injective h) (s : Fin r → ℂ) (p : Plan J x f s) :
    front x y z f s p ≤ coreSpace x y z f d h E := by
  intro w hw
  refine ⟨fun _ => w,tendsto_const_nhds,?_⟩
  refine (usable_slopes h hh p.eval p.mid).mono fun ρ hs => ?_
  let p' : Plan J x f (coreSlope h ρ) := ⟨p.eval,p.mid,p.owner,p.dest,hs⟩
  exact front_separated x y z f _ (coreVel h E ρ) p' d hw

/-- A leading crossed product is present if all earlier terms except
the evaluation and other packet centers vanish in one actual charge. -/
theorem extract_crossed (hh : Function.Injective h) (i : Fin r) (j : J → Fin r)
    (ho : ∀ l, x (j l) = x i) (hf : ∀ l, f (j l) = f i)
    (w : J → ℂ)
    (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (q : J) (hq : j q ≠ i) (hd : d (j q) = d i) (hwq : w q = 1)
    (hz : ∀ l, l ≠ q → j l ≠ i → w l ≠ 0 → d (j l) = d i → h (j q) < h (j l)) :
    output y z h E i (j q) ∈ coreSpace x y z f d h E := by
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
  have hp := charge_separated x y z f _ (coreVel h E ρ) p d w hw
  have hp' := (separated x y z f (coreSlope h ρ) (coreVel h E ρ) d).smul_mem
    (normalized (h i) t ρ) hp
  unfold sec
  rw [← Finset.smul_sum]
  exact hp'

theorem grid_of_core (ht : coreSpace x y z f d h E = ⊤) : GridSpan a b c r := by
  obtain ⟨ρ,_,hρ⟩ := exists_top ht
  obtain ⟨η,_,hη⟩ := exists_top hρ
  obtain ⟨θ,_,hθ⟩ := exists_top hη
  obtain ⟨δ,_,hδ⟩ := exists_top hθ
  exact grid_of_complex (complex_of_top _ y z hδ)

end

#print axioms actual_leader
#print axioms extract_crossed
#print axioms grid_of_core

end RectangularH3.Packet
