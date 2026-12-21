import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The generic extension used at (77): finite many true incidence
conditions, including a designated nonzero intersection on the star. -/
namespace RectangularH3.X2
open Module Submodule

variable {k E A : Type*} [Field k] [AddCommGroup E] [Module k E]

private theorem retain_inf_add_line_0245 (P N : Submodule k E) (x : E)
    (hx : x ∉ N ⊔ P) : (N ⊔ k ∙ x) ⊓ P = N ⊓ P := by
  apply le_antisymm
  · intro z hz
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hz.1
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hv
    have hz' : z = u + a • x := by rw [ha] ; exact he.symm
    have hax : a • x ∈ N ⊔ P := by
      have h := sub_mem (le_sup_right (a:=N) hz.2) (le_sup_left (b:=P) hu)
      rwa [hz',add_sub_cancel_left] at h
    have ha0 : a = 0 := by
      by_contra hn
      have hh := (N ⊔ P).smul_mem a⁻¹ hax
      rw [smul_smul, inv_mul_cancel₀ hn,one_smul] at hh
      exact hx hh
    have hzu : z = u := by simpa [ha0] using hz'
    exact ⟨by rw [hzu]; exact hu,hz.2⟩
  · exact inf_le_inf le_sup_left le_rfl

/-- Starting from the given star subspace S, extend to its literal target
dimension without enlarging any of the selected intersections. This is
a simultaneous choice over k, not a separate generic point for each flag. -/
theorem extend_prescribed_intersections_0245
    [Infinite k] [FiniteDimensional k E] [Finite A] [Nonempty A]
    (S : Submodule k E) (P : A → Submodule k E) (n : ℕ)
    (h : ∀ i, finrank k (S ⊔ P i) + n ≤ finrank k E) :
    ∃ N : Submodule k E, S ≤ N ∧ finrank k N = finrank k S+n ∧
      ∀ i, N ⊓ P i = S ⊓ P i := by
  classical
  induction n with
  | zero => exact ⟨S,le_rfl,(Nat.add_zero _).symm,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨N,hSN,hN,hInf⟩ := ih (fun i => Nat.le_trans (Nat.le_succ _) (h i))
    have hProper (i : A) : N ⊔ P i ≠ ⊤ := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq N (P i)
      have h0 := Submodule.finrank_sup_add_finrank_inf_eq S (P i)
      rw [hInf,hN] at h1
      have hi := h i
      intro ht
      rw [ht,finrank_top] at h1
      omega
    obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => N ⊔ P i) hProper
    let j : A := Classical.choice inferInstance
    have hxN : x ∉ N := fun hm => hx j (le_sup_left hm)
    have hx0 : x ≠ 0 := fun he => hxN (by rw [he]; exact N.zero_mem)
    have hDis : Disjoint N (k ∙ x) := by
      apply Submodule.disjoint_def.mpr
      intro z hzN hzX
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hzX
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        apply hxN
        simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using N.smul_mem a⁻¹ hzN
    refine ⟨N ⊔ k ∙ x,hSN.trans le_sup_left,?_,fun i => ?_⟩
    · have hR := Submodule.finrank_sup_add_finrank_inf_eq N (k ∙ x)
      rw [hDis.eq_bot,finrank_bot,add_zero,finrank_span_singleton hx0,hN] at hR
      exact hR
    · rw [retain_inf_add_line_0245 _ _ _ (hx i),hInf]

end RectangularH3.X2
#print axioms RectangularH3.X2.extend_prescribed_intersections_0245
