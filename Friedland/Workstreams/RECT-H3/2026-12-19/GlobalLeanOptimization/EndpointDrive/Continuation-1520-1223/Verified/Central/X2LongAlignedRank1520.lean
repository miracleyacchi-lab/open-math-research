import X2LongAlignedFullLiteral1442
import X2LongMassExtension1520

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule

/-- V24 (69),(70), aligned P=q*l and full-row regime Kl≤P(d+1).
The original p coefficients, optional extra evaluation labels, original
d-dimensional zero-mass difference space and same literal ordinary rows
suffice for actual full rank. This is one local long-primary exit; it
does not assert the separate common receiver (77) or nonaligned case. -/
theorem x2_long_aligned_rank1520 {p e l q K d : ℕ}
    (hl : 0<l) (hq : 2≤q) (hKpos : 0<K) (_he : e≤1)
    (hP : p+e=q*l) (hpK : K+3≤p) (hdp : d<p)
    (hbudget : K*l≤(p+e)*(d+1)) :
    ∃ A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l),
      ∃ V : Fin d→Fin p→ℂ,
      Function.Injective A.slope ∧ (∀ h,A.slope h≠0) ∧
      LinearIndependent ℂ V ∧ (∀ a,∑ j,V a j=0) ∧
      span ℂ (Set.range (ordinary0134 A)) ⊔
        span ℂ (Set.range (fun ah : Fin d×(Fin p⊕Fin e)=>
          primaryDifference0134 A ah.2 (V ah.1)))=⊤ := by
  classical
  -- Extra marks are evaluated, never inserted among p original knots.
  let m := (K-1)/q
  let w := K-m*q
  have hq0 : 0<q := by omega
  have hdiv : m*q≤K-1 := by
    have hh:=Nat.div_add_mod (K-1) q
    rw [Nat.mul_comm] at hh
    dsimp [m]
    omega
  have hdiv' : K≤(m+1)*q := by
    have hh:=Nat.div_add_mod (K-1) q
    rw [Nat.mul_comm] at hh
    have hr:=Nat.mod_lt (K-1) hq0
    dsimp [m]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hw : 0<w := by dsimp [w];omega
  have hwq : w≤q := by
    dsimp [w]
    rw [Nat.add_mul,Nat.one_mul] at hdiv'
    omega
  have hEq : w+m*q=K := by dsimp [w];omega
  have hKq : K≤q*(d+1) := by
    rw [hP,mul_assoc,mul_comm l (d+1),← mul_assoc] at hbudget
    exact Nat.le_of_mul_le_mul_right hbudget hl
  have hmd : m≤d := by
    have hh : K-1<(d+1)*q := by
      rw [Nat.mul_comm]
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq0).mpr hh)
  have hhK : w+m*q≤p := by rw [hEq];omega
  have hWitness := x2_long_aligned_full_span1442 (m:=m) hl hq0 hw hwq hP hhK
  dsimp only at hWitness
  rw [hEq] at hWitness
  obtain ⟨A,W,hS,hNZ,hLI,hMass,hSpan⟩ := hWitness
  obtain ⟨V,hV,hM,f,hf⟩ := long_extend_mass_zero1520 hmd hdp W hLI hMass
  refine ⟨A,V,hS,hNZ,hV,hM,?_⟩
  have hle : span ℂ (Set.range (fun ah : Fin m×(Fin p⊕Fin e)=>
        primaryDifference0134 A ah.2 (W ah.1))) ≤
      span ℂ (Set.range (fun ah : Fin d×(Fin p⊕Fin e)=>
        primaryDifference0134 A ah.2 (V ah.1))) := by
    apply span_mono
    rintro _ ⟨⟨a,h⟩,rfl⟩
    exact ⟨(f a,h),by simp [hf a]⟩
  apply top_unique
  rw [← hSpan]
  exact sup_le_sup le_rfl hle

#print axioms x2_long_aligned_rank1520
end RectangularH3.X2
