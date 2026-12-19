import CoreFanContactExtended308
import CoreFanLiteralSecondOpen307

/-! One polynomial readout per second arm, uniformly on the full
mark-plus-conormal chart. The own radial direction is included in
the actual preimage, and the raw second marks span on a principal open. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

def extendedLow309 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (u : σ → ℂ) (i : Fin r) :
    Submodule ℂ (Fin b → ℂ) :=
  ((extendedContact308 e f u).comap
    ((pairPoly300 i).map (eval (u ∘ e))).mulVecLin).map
      ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval (u ∘ e))).mulVecLin

theorem fan_extended_low_polynomial309 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) :
    ∃ d : Fin r → ℕ, ∃ Q : ∀ i, Matrix (Fin (d i)) (Fin b) (MvPolynomial σ ℂ),
      Generic (fun u => ∀ i,
        ker ((Q i).map (eval u)).mulVecLin = extendedLow309 e f u i) := by
  classical
  obtain ⟨d,A,hA⟩ := fan_extended_contact_polynomial308 e f
  let B := (pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (rename e)
  choose m Q hQ using fun i : Fin r =>
    fan_polynomial_projected_kernel287 (A * extendedPair308 e i) B
  refine ⟨m,Q,(hA.and (generic_forall hQ)).mono ?_⟩
  rintro u ⟨hu,hq⟩ i
  have h := hq i
  have hB : B.map (eval u) =
      (pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval (u ∘ e)) := by
    ext j k
    simp [B,Matrix.map_apply,eval_rename]
  rw [Matrix.map_mul,Matrix.mulVecLin_mul,LinearMap.ker_comp,hu,extendedPair_eval308,hB] at h
  exact h

theorem fan_extended_low_own_radial309 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (u : σ → ℂ) (i : Fin r) :
    (literalMarkOf294 (u ∘ e)).y i ∈ extendedLow309 e f u i :=
  fan_literal_own_radial307 (fun z => C (eval u (f z))) (u ∘ e) i

theorem fan_extended_low_joint_open309 (e : Arm293 a b c r ↪ σ) (hb : b ≤ r)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) :
    ∃ d : Fin r → ℕ, ∃ Q : ∀ i, Matrix (Fin (d i)) (Fin b) (MvPolynomial σ ℂ),
      Generic (fun u =>
        Submodule.span ℂ (Set.range (literalMarkOf294 (u ∘ e)).y) = ⊤ ∧
        ∀ i, ker ((Q i).map (eval u)).mulVecLin = extendedLow309 e f u i ∧
          (literalMarkOf294 (u ∘ e)).y i ∈ extendedLow309 e f u i) := by
  obtain ⟨d,Q,hQ⟩ := fan_extended_low_polynomial309 e f
  exact ⟨d,Q,((fan_literal_second_spans_open307 e hb).and hQ).mono
    (fun u ⟨hS,hK⟩ => ⟨hS,fun i => ⟨hK i,fan_extended_low_own_radial309 e f u i⟩⟩)⟩

#print axioms fan_extended_low_joint_open309
end
end RectangularH3.FortyEight.SmallWide
