import ResearchVerification.Friedland.RectH2.LocalParameters
import ResearchVerification.Friedland.RectH2.ActualPathBlocks

/-! Pinned f1228468 §3, aligned floor-zero branch B≤D.
The abstract one-product repair is surjective when G≤A and B≤D.
The following is the exact finite linear algebra and dimension budget
of the original proof, not the actual pole realization. -/
namespace ResearchVerification.Friedland.RectH2.AlignedSingleProduct

open Matrix Module LocalParameters ActualPathBlocks
open scoped BigOperators

section Selection
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

theorem selector_leftInverse (f : J → I) (hf : Function.Injective f) :
    (selector f).transpose*selector f=1 := by
  ext i j
  rw [right_select,Matrix.one_apply]
  change (if f j=f i then (1:ℂ) else 0)=if i=j then 1 else 0
  by_cases he : i=j
  · subst j
    simp
  · have hne : f j≠f i := fun hh => he (hf hh).symm
    rw [if_neg hne,if_neg he]

end Selection

section Bridge

variable {A D G B : Type} [Fintype A] [Fintype D]

noncomputable def bridge (L : Matrix G A ℂ) (R : Matrix B D ℂ) :
    Matrix A D ℂ →ₗ[ℂ] Matrix G B ℂ where
  toFun X := L*X*R.transpose
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

variable [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]

/-- Literal right inverse of the original one-product map.
Both factor matrices must be full-row-rank; it is not enough to
prescribe independent entries of the projected normal. -/
theorem surjective_of_right_inverses (L : Matrix G A ℂ) (R : Matrix B D ℂ)
    (I : Matrix A G ℂ) (J : Matrix D B ℂ)
    (hL : L*I=1) (hR : R*J=1) :
    Function.Surjective (bridge L R) := by
  intro Y
  refine ⟨I*Y*J.transpose,?_⟩
  change L*(I*Y*J.transpose)*R.transpose=Y
  have hRt : J.transpose*R.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using
      congrArg (fun M : Matrix B B ℂ => M.transpose) hR
  calc
    _ = (L*I)*Y*(J.transpose*R.transpose) := by
      simp only [Matrix.mul_assoc]
    _ = Y := by rw [hL,hRt,Matrix.one_mul,Matrix.mul_one]

theorem exists_surjective_bridge [DecidableEq A] [DecidableEq D]
    (f : G → A) (g : B → D)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ L : Matrix G A ℂ, ∃ R : Matrix B D ℂ,
      Function.Surjective (bridge L R) := by
  refine ⟨(selector f).transpose,(selector g).transpose,?_⟩
  exact surjective_of_right_inverses _ _ (selector f) (selector g)
    (selector_leftInverse f hf) (selector_leftInverse g hg)

end Bridge

theorem matrix_dimension (m n : ℕ) :
    finrank ℂ (Matrix (Fin m) (Fin n) ℂ)=m*n := by
  change finrank ℂ (Fin m → Fin n → ℂ)=m*n
  simp [Module.finrank_pi_fintype,Module.finrank_fintype_fun_eq_card]

/-- Original one-product rank GB, residual dimension AD−GB.
The maps here have the actual four source and target dimensions. -/
theorem exists_kernel_dimension (a d g b : ℕ)
    (hga : g≤a) (hbd : b≤d) :
    ∃ L : Matrix (Fin g) (Fin a) ℂ, ∃ R : Matrix (Fin b) (Fin d) ℂ,
      Function.Surjective (bridge L R) ∧
      finrank ℂ (LinearMap.ker (bridge L R))=a*d-g*b := by
  let f : Fin g → Fin a := fun i => ⟨i.val,i.isLt.trans_le hga⟩
  let h : Fin b → Fin d := fun i => ⟨i.val,i.isLt.trans_le hbd⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin a => k.val) hij
  have hh : Function.Injective h := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin d => k.val) hij
  obtain ⟨L,R,hs⟩ := exists_surjective_bridge f h hf hh
  refine ⟨L,R,hs,?_⟩
  have H := (bridge L R).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,matrix_dimension,matrix_dimension] at H
  omega

/-- In the aligned gate A>G and B≤D, the signed slack identity
bounds the remaining kernel by the p shared scalar tests.
The actual jointly realizable pole coefficients and compatible
diagonal completion remain separate geometric obligations. -/
theorem aligned_budget (b T q p : ℕ)
    (h : NarrowChart b T q p) (ha : Aligned T p) :
    let a := (A b q).toNat
    let g := (G b q).toNat
    let r := (B T p).toNat
    let d := (D T p).toNat
    g≤a ∧ r≤d ∧ a*d-g*r≤p := by
  dsimp only
  have hA : 0≤A b q := le_of_lt h.left_pos
  have hG : 0≤G b q := le_of_lt h.positive_G
  have hB : 0≤B T p := le_of_lt ha.1
  have hD : 0≤D T p := hB.trans ha.2.2
  have hAG := h.positive_a0
  unfold a0 at hAG
  have hga : (G b q).toNat≤(A b q).toNat := by omega
  have hBD : B T p ≤ D T p := ha.2.2
  have hbd : (B T p).toNat≤(D T p).toNat := by omega
  have hmul : (G b q).toNat*(B T p).toNat≤
      (A b q).toNat*(D T p).toNat := Nat.mul_le_mul hga hbd
  have hbudget : (A b q).toNat*(D T p).toNat≤
      (G b q).toNat*(B T p).toNat+p := by
    have he := (signed_identities b T q p).2.2.2.2
    have hz : A b q*D T p≤G b q*B T p+(p:ℤ) := by
      linarith only [he,h.slack_nonneg]
    have hc : (((A b q).toNat*(D T p).toNat : ℕ):ℤ)≤
        (((G b q).toNat*(B T p).toNat+p : ℕ):ℤ) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Int.toNat_of_nonneg hA,
        Int.toNat_of_nonneg hG,Int.toNat_of_nonneg hB,Int.toNat_of_nonneg hD] using hz
    exact_mod_cast hc
  exact ⟨hga,hbd,by omega⟩

#print axioms selector_leftInverse
#print axioms surjective_of_right_inverses
#print axioms exists_surjective_bridge
#print axioms matrix_dimension
#print axioms exists_kernel_dimension
#print axioms aligned_budget
end ResearchVerification.Friedland.RectH2.AlignedSingleProduct
