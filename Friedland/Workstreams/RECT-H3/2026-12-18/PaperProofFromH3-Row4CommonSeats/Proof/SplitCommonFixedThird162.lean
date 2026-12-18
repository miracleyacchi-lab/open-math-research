import SplitSeatAssembly160
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split162
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split159
open RectangularH3.FirstAxes.SixOne
open Centered.AmbientCharge
noncomputable section

variable {V J : Type*} {k e : ℕ}

/-- The third placement is held fixed. Distinct middle witnesses for each
seat suffice, provided the columns are evaluations of the same polynomial
families. The resulting common middle point also avoids all chart gates. -/
theorem common_middle_of_fixed_seats [Fintype J]
    (A : Matrix (Fin k) J (MvPolynomial V ℂ)) (slot : J → Fin e)
    (D : MvPolynomial V ℂ) (hD : D ≠ 0)
    (h : ∀ s : Fin e, ∃ p : V → ℂ,
      span ℂ (Set.range (fun j : {j : J // slot j=s} => (A.map (eval p)).col j.val))=⊤) :
    ∃ p : V → ℂ, eval p D ≠ 0 ∧
      span ℂ (Set.range (fun j => pair ((A.map (eval p)).col j) (axis (slot j))))=⊤ := by
  classical
  let M (s : Fin e) : Matrix (Fin k) {j : J // slot j=s} (MvPolynomial V ℂ) :=
    A.submatrix id Subtype.val
  have one : ∀ s, ∃ p : V → ℂ, Function.Surjective (((M s).map (eval p)).mulVec) := by
    intro s
    obtain ⟨p,hp⟩ := h s
    refine ⟨p,?_⟩
    change Function.Surjective ⇑(((M s).map (eval p)).mulVecLin)
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin]
    exact hp
  obtain ⟨p,hp,hA⟩ := normalized_common_receiver_open M one hD
  refine ⟨p,hp,span_of_fixed_seat_spans _ slot ?_⟩
  intro s
  have hs : LinearMap.range (((M s).map (eval p)).mulVecLin) = ⊤ :=
    LinearMap.range_eq_top.mpr (hA s)
  rw [Matrix.range_mulVecLin] at hs
  exact hs

/-- Same-chart receiver criterion in the original polynomial formulas.
Only the middle variables are specialized by the common-open argument. -/
theorem literal_receiver_of_separate_middle_witnesses [Fintype J] {b c : ℕ}
    (F : Matrix (Fin b) (Fin k) (MvPolynomial V ℂ))
    (G : Matrix (Fin c) (Fin e) ℂ)
    (Y : J → Fin b → MvPolynomial V ℂ) (Z : J → Fin c → ℂ)
    (slot : J → Fin e) (hz : ∀ j, vecMul (Z j) G=axis (slot j))
    (D : MvPolynomial V ℂ) (hD : D≠0)
    (localMid : ∀ s : Fin e,∃ p : V → ℂ,
      span ℂ (Set.range (fun j : {j : J // slot j=s} =>
        vecMul (fun i => eval p (Y j.val i)) (F.map (eval p))))=⊤) :
    ∃ p : V → ℂ, eval p D≠0 ∧ Function.Surjective
      ((literalReceiverMatrix F (G.map C) Y (fun j i => C (Z j i))).map (eval p)).mulVec := by
  let A : Matrix (Fin k) J (MvPolynomial V ℂ) := fun i j => vecMul (Y j) F i
  have ev (p : V → ℂ) (j : J) : (A.map (eval p)).col j =
      vecMul (fun i => eval p (Y j i)) (F.map (eval p)) := by
    funext i
    change eval p ((Y j ᵥ* F) i) = _
    simp only [Matrix.vecMul,dotProduct,map_sum,map_mul,Matrix.map_apply]
  obtain ⟨p,hp,hA⟩ := common_middle_of_fixed_seats A slot D hD (by simpa only [ev] using localMid)
  refine ⟨p,hp,surj_of_span_literal_receiver_eval _ _ _ _ _ ?_⟩
  have hg : (G.map C).map (eval p)=G := by ext i j; simp
  simpa only [ev,eval_C,hg,hz] using hA

#print axioms common_middle_of_fixed_seats
#print axioms literal_receiver_of_separate_middle_witnesses
end
end RectangularH3.SmallWide.Split162
