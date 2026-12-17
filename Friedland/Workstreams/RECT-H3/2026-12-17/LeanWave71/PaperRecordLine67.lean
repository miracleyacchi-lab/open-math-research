import PaperDominance57
import Mathlib.Analysis.Complex.Basic
open scoped Polynomial
namespace RectangularH3.Paper
theorem record_line_keeps_guard67 {ι : Type*} (y₀ y₁ : ι → ℂ)
    (f : MvPolynomial ι ℂ) (hf : MvPolynomial.eval y₁ f≠0)
    (G : ℂ[X]) (hG : G.eval 0≠0) :
    ∃ t : ℂ, G.eval t≠0 ∧
      MvPolynomial.eval (fun i => y₀ i+t*(y₁ i-y₀ i)) f≠0 := by
  let q : ι → ℂ[X] := fun i => Polynomial.C (y₀ i)+Polynomial.X*Polynomial.C (y₁ i-y₀ i)
  let F := MvPolynomial.eval₂Hom Polynomial.C q f
  have hF (t : ℂ) : F.eval t = MvPolynomial.eval (fun i => y₀ i+t*(y₁ i-y₀ i)) f := by
    change Polynomial.evalRingHom t (f.eval₂ Polynomial.C q)=_
    rw [MvPolynomial.eval₂_comp_left]
    have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
      ext z
      exact Polynomial.eval_C
    rw [he]
    change MvPolynomial.eval (fun i => (q i).eval t) f=_
    apply congrArg (fun r : ι → ℂ => MvPolynomial.eval r f)
    funext i
    simp [q]
  have hF1 : F.eval 1≠0 := by
    rw [hF]
    simpa using hf
  have h₀ : G≠0 := by intro h; exact hG (by simp [h])
  have h₁ : F≠0 := by intro h; exact hF1 (by simp [h])
  have hx : ∃ t : ℂ, (G*F).eval t≠0 := by
    by_contra! h
    exact (mul_ne_zero h₀ h₁) (Polynomial.funext (by simpa using h))
  obtain ⟨t,ht⟩ := hx
  rw [Polynomial.eval_mul,mul_ne_zero_iff,hF] at ht
  exact ⟨t,ht⟩
#print axioms record_line_keeps_guard67
end RectangularH3.Paper
