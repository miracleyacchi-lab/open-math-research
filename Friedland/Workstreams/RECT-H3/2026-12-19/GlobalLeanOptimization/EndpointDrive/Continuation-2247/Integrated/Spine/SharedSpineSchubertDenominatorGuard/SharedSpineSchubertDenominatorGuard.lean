import Mathlib.Algebra.MvPolynomial.Funext
namespace RectangularH3.SharedSpine
open MvPolynomial
/-- Transfer Schubert avoidance from a witnessed prescribed normal frame to
the very same raw chart as all contact guards, with denominator clearing.
The scalar rescaling does not change the frame's subspace. -/
theorem schubert_same_raw_denominator_guard
    {K X T G : Type} [Field K] [Infinite K] [Fintype G]
    (Q : MvPolynomial T K) (num : T → MvPolynomial X K)
    (den : MvPolynomial X K) (contact : G → MvPolynomial X K)
    (B : (X → K) → T → K) (hB : ∀ x t, eval x (num t) = eval x den * B x t)
    (x₀ : X → K) (hd₀ : eval x₀ den ≠ 0) (hQ₀ : eval (B x₀) Q ≠ 0)
    (hc : ∀ g, contact g ≠ 0) :
    ∃ x : X → K, eval x den ≠ 0 ∧ (∀ g, eval x (contact g) ≠ 0) ∧
      ∃ d : K, d ≠ 0 ∧ eval (fun t => d * B x t) Q ≠ 0 := by
  classical
  let c := (eval x₀ den)⁻¹
  let n := fun t => C c * num t
  let Z := aeval n Q
  have hZ (x : X → K) : eval x Z = eval (fun t => (c * eval x den) * B x t) Q := by
    change aeval x (aeval n Q) = aeval (fun t => (c * eval x den) * B x t) Q
    rw [comp_aeval_apply]
    apply congrArg (fun f : T → K => aeval f Q)
    funext t
    change eval x (C c * num t) = _
    rw [map_mul,eval_C,hB,mul_assoc]
  have hn : Z ≠ 0 := by
    intro h
    have hz := hZ x₀
    rw [h,map_zero] at hz
    have hd : c * eval x₀ den = 1 := inv_mul_cancel₀ hd₀
    simp only [hd,one_mul] at hz
    exact hQ₀ hz.symm
  have hd : den ≠ 0 := by
    rintro rfl
    exact hd₀ (map_zero _)
  let P := (∏ g, contact g) * (den * Z)
  have hp : P ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun g _ => hc g)) (mul_ne_zero hd hn)
  obtain ⟨x,hx⟩ : ∃ x : X → K, eval x P ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  dsimp only [P] at hx
  rw [map_mul,map_mul,map_prod,mul_ne_zero_iff,mul_ne_zero_iff] at hx
  exact ⟨x,hx.2.1,fun g => Finset.prod_ne_zero_iff.mp hx.1 g (Finset.mem_univ _), c * eval x den,
    mul_ne_zero (inv_ne_zero hd₀) hx.2.1, hZ x ▸ hx.2.2⟩
#print axioms schubert_same_raw_denominator_guard
end RectangularH3.SharedSpine
