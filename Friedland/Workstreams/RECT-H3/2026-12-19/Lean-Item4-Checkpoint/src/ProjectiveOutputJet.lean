import ProjectiveGauge

/-! At one output the genuine infinitesimal frame, product and row-arm
variations have zero dual annihilator in a marked-record chart. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
universe uO
variable {K H J D L W : Type*} {O₀ : Type uO} [Field K] [Fintype H] [Fintype J] [Fintype D]
  [Fintype L] [Fintype O₀] [DecidableEq H] [DecidableEq J] [DecidableEq L]
  {A P T : J → Type*} {B U : J → Type uO} [∀ j, Fintype (A j)] [∀ j, Fintype (P j)]
  [∀ j, Fintype (T j)] [∀ j, Fintype (B j)] [∀ j, Fintype (U j)]

abbrev Coord (H J L : Type*) := (Option H ⊕ L) × Option J

abbrev OwnerAt (U B : J → Type uO) (O₀ : Type uO) : Option J → Type uO
  | none => O₀
  | some j => U j ⊕ B j

instance (j : Option J) : Fintype (OwnerAt U B O₀ j) := by
  cases j <;> (unfold OwnerAt; infer_instance)

def secondBasis (j : Option J) : Option J → K := Pi.single j 1

def literalVelocity (x u : Option H ⊕ L → K) (j : Option J) (v : Option J → K) :
    Coord H J L → K :=
  productVelocity x u (secondBasis j) v

theorem move_first (F : Matrix D (Option H⊕L) K) (x u : Option H⊕L → K) :
    slice F *ᵥ literalVelocity (J:=J) x u none 0 = F *ᵥ u := by
  simp only [literalVelocity,productVelocity,Matrix.mulVec_add,slice_product,
    secondBasis,Pi.single_eq_same,one_smul,Pi.zero_apply,zero_smul,add_zero]

theorem move_second (F : Matrix D (Option H⊕L) K) (x : Option H⊕L → K) (j : J) :
    slice F *ᵥ literalVelocity (j:=some j) x 0 (secondBasis none) = F *ᵥ x := by
  simp only [literalVelocity,productVelocity,Matrix.mulVec_add,slice_product,
    Matrix.mulVec_zero,smul_zero,secondBasis,Pi.single_eq_same,one_smul,zero_add]

def reconstructed (w : J → H → K) (α : Alpha H J D K) (β : Beta H L D K) :
    Matrix (Coord H J L) D K := Matrix.of (fun p d => coeff w α β p.2 p.1 d)

variable [Fintype W]

/-- All actual differential components for a distinguished output. Each
permissible velocity changes only its own owner product. One common basis
inverse is used throughout. The quotient chart must have exactly the
advertised owner kernel; no additional hidden radial relations are allowed. -/
theorem output_jet_annihilator
    (F : Matrix D (Option H ⊕ L) K) (hF : Function.Surjective F.mulVec)
    (x : ∀ j, U j ⊕ B j → Charts A P T B j → K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (w : J → H → K) (hw : FullEval w) (e : H ↪ J)
    (hn : NoList (pullFrame F aa tt) x aa tt w)
    (X : ∀ j, OwnerAt U B O₀ j → Option H ⊕ L → K)
    (hX : ∀ j o z, X (some j) o (Equiv.sumCongr (aa j) (tt j) z) = x j o z)
    (sel : (Σ j, OwnerAt U B O₀ j) ↪ Coord H J L)
    (G G' : Matrix (Coord H J L) (Coord H J L) K)
    (hGG' : G*G'=1) (Q : Matrix W (Coord H J L) K)
    (hker : ∀ s, (Q*G) *ᵥ s = 0 → ∀ i, i ∉ Set.range sel → s i=0)
    (hG : ∀ j o z, G z (sel ⟨j,o⟩) = if z.2=j then X j o z.1 else 0)
    (α : Alpha H J D K) (β : Beta H L D K)
    (hframe : ∀ f : Matrix D W K, pairing (reconstructed w α β) (f*Q)=0)
    (hmove : ∀ j o u v, pairing (reconstructed w α β) (-(slice F *
      (Matrix.of fun i c => if c=sel ⟨j,o⟩ then literalVelocity (X j o) u j v i else 0)*G'))=0)
    (hrow : ∀ h : H, ∀ t : J→K, (∀ i, ∑ j, w j i * t j=0) →
      pairing (reconstructed w α β) (rowGauge F (some h) t)=0) :
    α=0 ∧ β=0 := by
  classical
  let letd := reconstructed w α β
  let v (j : Option J) (o : OwnerAt U B O₀ j) (d : D) := (G'*letd) (sel ⟨j,o⟩) d
  have hsplit (j : Option J) (z : Option H⊕L) (d : D) :
      coeff w α β j z d = ∑ o, X j o z * v j o d := by
    have he := basis_support sel G G' hGG' Q letd (frame_forces letd Q hframe) hker (z,j) d
    rw [Fintype.sum_sigma] at he
    simp only [hG,ite_mul,zero_mul] at he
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
    have he := single_move letd (slice F) G' (sel ⟨none,o⟩)
      (literalVelocity (X none o) u none 0) (hmove none o u 0)
    rw [move_first,hu] at he
    exact he
  have ho (j : J) (o : OwnerAt U B O₀ (some j)) :
    ∑ d, v (some j) o d * (pullFrame F aa tt j *ᵥ x j o) d = 0 := by
    have he := single_move letd (slice F) G' (sel ⟨some j,o⟩)
      (literalVelocity (X (some j) o) 0 (some j) (secondBasis none))
      (hmove (some j) o 0 (secondBasis none))
    rw [move_second] at he
    have hh : F *ᵥ X (some j) o = pullFrame F aa tt j *ᵥ x j o := by
      funext d
      rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum,
        ← (Equiv.sumCongr (aa j) (tt j)).sum_comp (fun z => F d z * X (some j) o z)]
      simp only [hX,pullFrame,Matrix.of_apply]
    rwa [hh] at he
  apply annihilator_zero F x aa tt w hw e hn α β (fun j => v (some j))
  · intro z d
    simp [hsplit,hz]
  · intro j z d
    simp only [hsplit,hX]
  · exact ho
  · intro h t ht
    rw [← gauge_pair F w α β h t]
    exact hrow h t ht

#print axioms output_jet_annihilator
end
end RectangularH3.Projective
