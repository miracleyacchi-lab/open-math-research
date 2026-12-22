import SharedSpineCase3aFormula4AtNativePoint
import SharedSpineCase3aActualDefectAndSlack
import SharedSpineActualCharge

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

set_option maxHeartbeats 1600000 in
/-- The Case 3a endpoint consumes the actual physical maximum and numerical
Schubert incidence at that same point. No separate defect or slack input. -/
theorem actual_case3a_grid_from_native_point
    {a b c μ w m p H s j : ℕ} {n q I : Type} [Fintype q] [Fintype I]
    (hs : Strict a b c) (ha : 13 ≤ a)
    (hF : L a b + 10 ≤ deficit a b c) (hHalf : 2*(deficit a b c-b) ≤ b) :
    let r := expected a b c
    let E := deficit a b c
    let f := E-L a b
    let k := halfK b (E-b) (a-2) f
    ∀
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (_hx : ∀ i, x i (pa i) ≠ 0) (_hy : ∀ i, y i (pb i) ≠ 0)
    (N : RawIndex a b c → ℂ)
    (er : Fin μ ⊕ n ≃ RawArm a b c r) (ec : Fin μ ⊕ q ≃ RawIndex a b c)
    (_hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (_hN : originalNormalMatrix x y z *ᵥ N = 0)
    (_hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ μ)
    (_hMaxNormal : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ)
      (z' : Fin r → Fin c → ℂ) (N' : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = μ → originalNormalMatrix x' y' z' *ᵥ N' = 0 →
      finrank ℂ (LinearMap.range (rawNormal N')) ≤ p)
    (_hp : finrank ℂ (LinearMap.range (rawNormal N)) = p)
    (keep : Fin w ↪ Fin r) (_ow : {i : Fin r // i ∉ Set.range keep})
    (bU : ∀ i, Basis I ℂ (rawPairZeroChart (pa i) (pb i)))
    (localRows : ∀ i : {i : Fin r // i ∉ Set.range keep}, Fin w → rawPairZeroChart (pa i.val) (pb i.val))
    (_hOut : ∀ i : {i : Fin r // i ∉ Set.range keep},
      Matrix.det (Matrix.of (fun t l : Fin w =>
        rawNormal N (z (keep l)) (pairD (x i.val) (localRows i t).val.1
          (y i.val) (localRows i t).val.2))) ≠ 0)
    (_hW : ∀ i, (actual_static_support_restriction N (x i) (y i) (fun t => (bU i t).val)).rank = w)
    (_hMaxW : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N' : RawIndex a b c → ℂ), (∀ i, x' i (pa i) ≠ 0) → (∀ i, y' i (pb i) ≠ 0) →
      (originalNormalMatrix x' y' z').rank = μ → originalNormalMatrix x' y' z' *ᵥ N' = 0 →
      finrank ℂ (LinearMap.range (rawNormal N')) = p →
      ∀ i, (actual_static_support_restriction N' (x' i) (y' i) (fun t => (bU i t).val)).rank ≤ w)
    (_hw : 0 < w) (_hDepth : m+j+w = (a-1)+(b-1))
    (_hpw : p = w+s) (_hEH : E = p+H)
    (_hSchubert : k*(m+j)*s ≤ p*H)
    (_hRadial : finrank ℂ (radialSpan x y) = r)
    (_hV : ∀ i, finrank ℂ (LinearMap.range (((radialSpan x y).mkQ.comp
      (pairDLinear (x i) (y i))).comp (rawPairZeroChart (pa i) (pb i)).subtype)) = (a-1)+(b-1))
    (_hRad : ∀ i, finrank ℂ ((actualRawJ (x i) (y i) (z i) (rawNormal N)
      (rawPairZeroChart (pa i) (pb i))).map (((radialSpan x y).mkQ.comp
      (pairDLinear (x i) (y i))).comp (rawPairZeroChart (pa i) (pb i)).subtype)) = m) ,
    GridSpan a b c r := by
  classical
  dsimp only
  intro x y z pa pb hx hy N er ec hPivot hN hMax hMaxNormal hp keep ow bU localRows
    hOut hW hMaxW hw hDepth hpw hEH hSchubert hRadial hV hRad
  by_contra hn
  have hab := hs.ordered₁
  have hc := hs.ordered₂
  have hL : L a b = (a-1)+(b-1) := by unfold L; omega
  have hEB : b ≤ deficit a b c := by omega
  have hδ : deficit a b c-b ≤ b/2 := (Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ))).2 (by simpa only [Nat.mul_comm] using hHalf)
  have hEUpper : deficit a b c ≤ b + b/2 := calc
    deficit a b c = b + (deficit a b c-b) := (Nat.add_sub_of_le hEB).symm
    _ ≤ b + b/2 := Nat.add_le_add_left hδ b
  have hb : 42 ≤ b := by omega
  have hα := halfHighAlpha hs ha hEUpper hb
  have hCpos : (0:ℚ) < (c:ℚ) := by exact_mod_cast (show 0 < c by omega)
  have hdiv : (L a b:ℚ)/(c:ℚ) ≤ 162/1000 := by linarith
  have hLQ := (div_le_iff₀ hCpos).mp hdiv
  have hCL : (2:ℚ)*(L a b:ℚ) < (c:ℚ) := by linarith
  have hCL' : 2*L a b < c := by exact_mod_cast hCL
  have hpC : p < c := by omega
  have hfL : deficit a b c - L a b ≤ L a b := by omega
  obtain ⟨hE,hν0,hν,hσ⟩ := actual_case3a_defect_and_slack hs
    x y z (fun i => rawPairZeroChart (pa i) (pb i)) hRadial hn
  have hσ' := hσ
  rw [hL] at hσ'
  have hBudget : deficit a b c = (a-1)+(b-1)+(deficit a b c-L a b) := by omega
  have hI := actual_case3a_formula4_at_native_point x y z pa pb hx hy N er ec hPivot hN
    hMax hMaxNormal hp hpC keep ow bU localRows hOut hW hMaxW
    (by omega) (by omega) (by omega) (by omega) hw hν0 hDepth hBudget hpw hSchubert
    hV hRad hE hEH hν hσ'
  apply actual_half_width_no_charge hs ha hF hHalf
  rw [hL]
  simpa only [hL] using hI

#print axioms actual_case3a_grid_from_native_point
end RectangularH3.SharedSpine.Literal
