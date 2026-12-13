import Mathlib

/-! Standalone common injectivity and degree-one packet degeneration.
The polynomial matrices are actual selected equation families, not free
quotient coefficients. The local factor realization is a separate task.
The common-injectivity proof is adapted from SatellitePrefixRank,
avoiding its finite satellite-template imports. -/
namespace ResearchVerification.Friedland.SquareH2.SubmissionPacket

open Matrix MvPolynomial
open scoped BigOperators

theorem injectivity_polynomial {I U P : Type} [Fintype I] [Fintype U]
    (M : Matrix I U (MvPolynomial P ℂ)) (x₀ : P → ℂ)
    (h₀ : Function.Injective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P ℂ, Q ≠ 0 ∧ ∀ x : P → ℂ,
      eval x Q ≠ 0 → Function.Injective (M.map (eval x)).mulVec := by
  classical
  let A := M.map (eval x₀)
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₀)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  let D := B.map (MvPolynomial.C : ℂ →+* MvPolynomial P ℂ)*M
  have hEval (x : P → ℂ) : eval x D.det=(B*M.map (eval x)).det := by
    have hconst : (B.map (MvPolynomial.C : ℂ →+* MvPolynomial P ℂ)).map
        (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show D=_ from rfl,
      Matrix.map_mul,hconst]
  have hvalue : eval x₀ D.det=1 := by rw [hEval,← show A=M.map (eval x₀) from rfl,hBA,Matrix.det_one]
  refine ⟨D.det,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [hEval] at hx
    have hi : Function.Injective (B*M.map (eval x)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro v w h
    apply hi
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]

theorem common_injective {K P : Type} [Fintype K]
    (I U : K → Type) [∀ k,Fintype (I k)] [∀ k,Fintype (U k)]
    (M : ∀ k,Matrix (I k) (U k) (MvPolynomial P ℂ))
    (h : ∀ k,∃ x : P → ℂ,Function.Injective ((M k).map (eval x)).mulVec) :
    ∃ x : P → ℂ,∀ k,Function.Injective ((M k).map (eval x)).mulVec := by
  classical
  choose x hx using h
  choose Q hQ hgood using fun k => injectivity_polynomial (M k) (x k) (hx k)
  have hprod : (∏ k,Q k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k)
  have he : ∃ v : P → ℂ,eval v (∏ k,Q k) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [hn v,map_zero]
  obtain ⟨v,hv⟩ := he
  have H : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  exact ⟨v,fun k => hgood k v
    (Finset.prod_ne_zero_iff.mp H k (Finset.mem_univ k))⟩

section Packet

variable {B : Type} [Fintype B] [DecidableEq B]
variable {I U : B → Type} [∀ b,Fintype (U b)]

def diag (M : Matrix (Σ b,I b) (Σ b,U b) ℂ) (b : B) :
    Matrix (I b) (U b) ℂ :=
  fun i j => M ⟨b,i⟩ ⟨b,j⟩

noncomputable def masked (M : Matrix (Σ b,I b) (Σ b,U b) ℂ) (t : ℂ) :
    Matrix (Σ b,I b) (Σ b,U b) ℂ :=
  fun i j => if i.1=j.1 then M i j else t*M i j

theorem zero_mask_injective (M : Matrix (Σ b,I b) (Σ b,U b) ℂ)
    (h : ∀ b,Function.Injective (diag M b).mulVec) :
    Function.Injective (masked M 0).mulVec := by
  classical
  intro v w he
  have hs (b : B) (i : I b) (x : (Σ b,U b) → ℂ) :
      (masked M 0).mulVec x ⟨b,i⟩ = (diag M b).mulVec (fun j => x ⟨b,j⟩) i := by
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single b]
    · simp [masked,diag]
    · intro d _ hne
      simp [masked,Ne.symm hne]
    · intro hn
      exact (hn (Finset.mem_univ b)).elim
  funext j
  obtain ⟨b,j⟩ := j
  have hlocal : (diag M b).mulVec (fun j => v ⟨b,j⟩) =
      (diag M b).mulVec (fun j => w ⟨b,j⟩) := by
    funext i
    rw [← hs b i v,← hs b i w,he]
  exact congrFun (h b hlocal) j

variable [∀ b,Fintype (I b)]

noncomputable def family (M : Matrix (Σ b,I b) (Σ b,U b) ℂ) :
    Matrix (Σ b,I b) (Σ b,U b) (MvPolynomial Unit ℂ) :=
  fun i j => if i.1=j.1 then C (M i j) else X ()*C (M i j)

omit [Fintype B] [∀ b,Fintype (U b)] [∀ b,Fintype (I b)] in
theorem eval_family (M : Matrix (Σ b,I b) (Σ b,U b) ℂ) (t : ℂ) :
    (family M).map (eval (fun _ : Unit => t)) = masked M t := by
  ext i j
  by_cases h : i.1=j.1 <;> simp [family,masked,h]

/-- Rectangular packets: no selected square row minor is needed
in the statement. One nonzero parameter works for all packets. -/
theorem exists_masked_injective (M : Matrix (Σ b,I b) (Σ b,U b) ℂ)
    (h : ∀ b,Function.Injective (diag M b).mulVec) :
    ∃ t : ℂ,t ≠ 0 ∧ Function.Injective (masked M t).mulVec := by
  have h0 : Function.Injective ((family M).map (eval (fun _ : Unit => (0:ℂ)))).mulVec := by
    rw [eval_family]
    exact zero_mask_injective M h
  obtain ⟨Q,hQ,hgood⟩ := injectivity_polynomial (family M) (fun _ => 0) h0
  have hn : Q*X () ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ v : Unit → ℂ,eval v (Q*X ()) ≠ 0 := by
    by_contra! H
    apply hn
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul,eval_X] at hv
  have hc : v=(fun _ => v ()) := by funext i; cases i; rfl
  refine ⟨v (), (mul_ne_zero_iff.mp hv).2,?_⟩
  have hi := hgood v (mul_ne_zero_iff.mp hv).1
  rw [hc,eval_family] at hi
  exact hi

end Packet

#print axioms common_injective
#print axioms zero_mask_injective
#print axioms exists_masked_injective
end ResearchVerification.Friedland.SquareH2.SubmissionPacket
