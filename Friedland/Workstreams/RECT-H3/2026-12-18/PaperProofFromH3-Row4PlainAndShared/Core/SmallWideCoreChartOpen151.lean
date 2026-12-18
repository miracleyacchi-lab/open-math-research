import KernelOrbit28
import MixedContactConormal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Full-row genuine product rank lets the exact witness quotient basis
be chosen as polynomial rows locally, rather than as independent quotient
variables. This does not prove dominance of the later record map. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {σ : Type*} {R G N : ℕ}

theorem exact_core_chart151 (A : Matrix (Fin R) (Fin N) ℂ) (F : Matrix (Fin G) (Fin N) ℂ)
    (hdim : R+G=N) (hA : Function.Surjective A.mulVec) (hF : Function.Surjective F.mulVec)
    (hFA : F * Aᵀ = 0) :
    LinearIndependent ℂ A.row ∧
    LinearMap.ker F.mulVecLin = span ℂ (Set.range A.row) := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  have ht : Bᵀ * Aᵀ = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using (congrArg Matrix.transpose hB)
  have hinj : Function.Injective Aᵀ.mulVec := by
    intro u v he
    have hh := congrArg (fun f => Bᵀ.mulVec f) he
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec,Matrix.one_mulVec] at hh
    exact hh
  have hi : LinearIndependent ℂ A.row := Matrix.mulVec_injective_iff.mp hinj
  refine ⟨hi,(Submodule.eq_of_le_of_finrank_le ?_ ?_).symm⟩
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hh := congrArg (fun M : Matrix (Fin G) (Fin R) ℂ => M.mulVec (Pi.single i 1)) hFA
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,Matrix.zero_mulVec] at hh
    exact hh
  · rw [finrank_span_eq_card hi,Fintype.card_fin]
    have hd := F.mulVecLin.finrank_range_add_finrank_ker
    have ht' : LinearMap.range F.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr (show Function.Surjective F.mulVecLin from hF)
    rw [ht',finrank_top,show finrank ℂ (Fin G → ℂ) = G by simp,
      show finrank ℂ (Fin N → ℂ) = N by simp] at hd
    omega

/-- Preserve a genuine witness quotient exactly, then reopen its full
rank by polynomial conditions in only the original marked factors. -/
theorem core_chart_through151 (A : Matrix (Fin R) (Fin N) (MvPolynomial σ ℂ))
    (F : Matrix (Fin G) (Fin N) ℂ) (z : σ → ℂ) (hdim : R+G=N)
    (hA : Function.Surjective (A.map (eval z)).mulVec) (hF : Function.Surjective F.mulVec)
    (hFA : F * (A.map (eval z))ᵀ = 0) :
    ∃ W : Matrix (Fin G) (Fin N) (MvPolynomial σ ℂ),
      W.map (eval z) = F ∧
      (∀ x, W.map (eval x) * (A.map (eval x))ᵀ = 0) ∧
      Contact.Generic (fun x =>
        LinearIndependent ℂ (A.map (eval x)).row ∧
        Function.Surjective (W.map (eval x)).mulVec ∧
        LinearMap.ker (W.map (eval x)).mulVecLin = span ℂ (Set.range (A.map (eval x)).row)) := by
  have hm (x : σ → ℂ) :
      Gale.rankC (A.map (eval x)) ≤ Gale.rankC (A.map (eval z)) := by
    have hR : Gale.rankC (A.map (eval z)) = R := by
      change finrank ℂ (LinearMap.range (A.map (eval z)).mulVecLin) = R
      rw [LinearMap.range_eq_top.mpr (show Function.Surjective (A.map (eval z)).mulVecLin from hA),
        finrank_top]
      simp
    rw [hR]
    have hs := Submodule.finrank_mono (le_top : LinearMap.range (A.map (eval x)).mulVecLin ≤ ⊤)
    simpa using hs
  have hv (i : Fin G) : (A.map (eval z)).mulVec (F.row i) = 0 := by
    funext j
    have hh := congrFun (congrFun hFA i) j
    change ∑ k, (A.map (eval z)) j k * F i k = 0
    change ∑ k, F i k * (A.map (eval z)) j k = 0 at hh
    simpa only [mul_comm] using hh
  choose W hW hWgen using fun i => section_at_max28 A z hm (F.row i) (hv i)
  have hWe : (Matrix.of W).map (eval z) = F := by
    ext i j
    exact congrFun (hW i) j
  have hk (x : σ → ℂ) (i : Fin G) :
      (A.map (eval x)).mulVec (eval x ∘ W i) = 0 :=
    Mixed.kernel_eval A (W i) (kernel_identity28 A (W i) (hWgen i)) x
  have hh (x : σ → ℂ) : (Matrix.of W).map (eval x) * (A.map (eval x))ᵀ = 0 := by
    ext i j
    have he := congrFun (hk x i) j
    change ∑ k, eval x (W i k) * (A.map (eval x)) j k = 0
    change ∑ k, (A.map (eval x)) j k * eval x (W i k) = 0 at he
    simpa only [mul_comm] using he
  have ha := Contact.generic_surjective A ⟨z,hA⟩
  have hf := Contact.generic_surjective (Matrix.of W) ⟨z,by rwa [hWe]⟩
  exact ⟨Matrix.of W,hWe,hh,(ha.and hf).mono (fun x ⟨hx,hx'⟩ =>
    ⟨(exact_core_chart151 _ _ hdim hx hx' (hh x)).1,hx',
     (exact_core_chart151 _ _ hdim hx hx' (hh x)).2⟩)⟩

#print axioms exact_core_chart151
#print axioms core_chart_through151
end
end RectangularH3.FortyEight.SmallWide
