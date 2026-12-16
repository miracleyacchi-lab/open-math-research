import ProjectiveRawSupport

/-! The local NoList criterion actually forces a full row rank on the literal
output of the single raw chart. The velocity tests below are not hypotheses:
they come from individual columns of the displayed raw matrix. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
universe uO
variable {K H J L : Type*} {O₀ : Type uO} [Field K] [Fintype H] [Fintype J]
  [Fintype L] [Fintype O₀] [DecidableEq H] [DecidableEq J] [DecidableEq L]
  {A P T : J → Type*} {B U : J → Type uO} [∀ j, Fintype (A j)] [∀ j, Fintype (P j)]
  [∀ j, Fintype (T j)] [∀ j, Fintype (B j)] [∀ j, Fintype (U j)]
  {D : Option J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem raw_localRows_of_NoList
    (es : Option H ↪ Option J) (eb : ∀ j,OwnerAt U B O₀ j ⊕ D j ≃ Axis (Option H) L)
    (p : ChartInputs (Option H) L (Option J) K D)
    (M : Matrix (Coord H J L) (Coord H J L) K)
    (hM : blockDiagonal p.1 * M=1) (hY : p.2.1.det ≠ 0) (hB : ∀ j,(p.2.2 j).det ≠ 0)
    (F : Matrix (D none) (Option H ⊕ L) K) (hF : Function.Surjective F.mulVec)
    (hQ : recv (chartSelector eb p.2.2 * M) none = slice F)
    (x : ∀ j, U j ⊕ B j → Charts A P T B j → K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (w : J → H → K) (hw : FullEval w) (e : H ↪ J)
    (hwY : ∀ h j,p.2.1 j (es h)=selected w h j)
    (hn : NoList (pullFrame F aa tt) x aa tt w)
    (hX : ∀ j o z, (p.1 (some j)).col (eb (some j) (.inl o))
      (Equiv.sumCongr (aa j) (tt j) z) = x j o z) :
    Function.Surjective (localRows (actualMatrix (rawChart es eb p) M) none).mulVec := by
  classical
  apply matrix_onto_of_pairing
  intro Z hZ
  let α := anchorPull p.2.1 Z
  let β := tailPull Z
  let G := blockDiagonal p.1
  let Q := chartSelector eb p.2.2 * M
  let sel := ownerSel eb
  let X (j : Option J) (o : OwnerAt U B O₀ j) := (p.1 j).col (eb j (.inl o))
  let letd := reconstructed w α β
  have h (u) : pairing letd (rawTest es eb p M none u)=0 := by
    have hz := hZ u
    rw [rawTest_pull,pull_record es p.2.1 w hwY] at hz
    exact hz
  have hframe : Q*letd=0 := rawTest_frame es eb p M none letd h
  let v (j : Option J) (o : OwnerAt U B O₀ j) (d : D none) := (M*letd) (sel ⟨j,o⟩) d
  have hsplit (j : Option J) (z : Option H⊕L) (d : D none) :
      coeff w α β j z d = ∑ o, X j o z * v j o d := by
    have he := basis_support sel G M hM Q letd hframe (raw_kernel eb p M hM hB) (z,j) d
    rw [Fintype.sum_sigma] at he
    simp only [G,sel,raw_owner,ite_mul,zero_mul] at he
    have eSum (i : Option J) :
        (∑ o : OwnerAt U B O₀ i, if j=i then X i o z * v i o d else 0) =
        if j=i then ∑ o : OwnerAt U B O₀ i, X i o z * v i o d else 0 := by
      by_cases hh : j=i <;> simp [hh]
    change coeff w α β j z d = ∑ i, ∑ o : OwnerAt U B O₀ i,
      if j=i then X i o z * v i o d else 0 at he
    simp only [eSum,Fintype.sum_ite_eq] at he
    exact he
  have hz (o : OwnerAt U B O₀ none) : v none o=0 := by
    apply dotProduct_eq_zero
    intro r
    obtain ⟨u,hu⟩ := hF r
    have hsingle (a : Axis (Option H) L) :
        ∑ d, v none o d * F d a=0 := by
      have ht := rawTest_first es eb p M none letd h o a
      rw [hQ] at ht
      have hh := single_move letd (slice F) M (sel ⟨none,o⟩)
        (product (Pi.single a (1:K)) (Pi.single none 1)) ht
      rw [slice_product,Pi.single_eq_same,one_smul,Matrix.mulVec_single_one] at hh
      exact hh
    rw [← hu,dotProduct]
    simp only [Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    simp only [← mul_assoc,← Finset.sum_mul,hsingle,zero_mul]
  have ho (j : J) (o : OwnerAt U B O₀ (some j)) :
    ∑ d, v (some j) o d * (pullFrame F aa tt j *ᵥ x j o) d = 0 := by
    have ht := rawTest_second es eb p M none letd h (some j) o
    rw [hQ] at ht
    have he := single_move letd (slice F) M (sel ⟨some j,o⟩)
      (product (X (some j) o) (Pi.single none 1)) ht
    rw [slice_product,Pi.single_eq_same,one_smul] at he
    have hh : F *ᵥ X (some j) o = pullFrame F aa tt j *ᵥ x j o := by
      funext d
      rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum,
        ← (Equiv.sumCongr (aa j) (tt j)).sum_comp (fun z => F d z * X (some j) o z)]
      simp only [X,hX,pullFrame,Matrix.of_apply]
    rwa [hh] at he
  have hak : α=0 ∧ β=0 := by
    apply annihilator_zero F x aa tt w hw e hn α β (fun j => v (some j))
    · intro z d
      simp [hsplit,hz]
    · intro j z d
      simp only [hsplit,X,hX]
    · exact ho
    · intro a t ht
      rw [← gauge_pair F w α β a t,← gauge_product]
      have hp : ∀ i, ∑ j, Option.elim j 0 t * p.2.1 j (es i)=0 := by
        intro i
        cases i with
        | none => simp [hwY,selected,Fintype.sum_option]
        | some i => simpa [hwY,selected,Fintype.sum_option,mul_comm] using ht i
      have he := rawTest_row es eb p M none letd h (some a) (fun j => j.elim 0 t) hY hp
      rw [hQ] at he
      exact he
  exact pull_faithful p.2.1 hY Z hak.1 hak.2

#print axioms raw_localRows_of_NoList
end
end RectangularH3.Projective
