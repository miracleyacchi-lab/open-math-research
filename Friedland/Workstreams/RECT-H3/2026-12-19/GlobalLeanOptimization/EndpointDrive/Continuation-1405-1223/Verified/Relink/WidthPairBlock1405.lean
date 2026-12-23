import WidthDualConsumer1302
import Mathlib.Data.Matrix.Block
namespace RectangularH3.WidthStep
open Matrix
open scoped BigOperators

/-- Exact algebra of the physical high-kernel to low-cokernel repair:
one known low augment may be replaced by the actual first-order
column as soon as a low conormal detects the latter. -/
theorem replace_low_column1405 {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (y x q : I→ℂ)
    (hy : Function.Surjective (Matrix.fromCols M (Matrix.of (fun i (_:Unit)=>y i))).mulVec)
    (hq : Mᵀ.mulVec q=0) (hqx : dotProduct q x≠0) :
    Function.Surjective (Matrix.fromCols M (Matrix.of (fun i (_:Unit)=>x i))).mulVec := by
  classical
  let Y : Matrix I Unit ℂ := Matrix.of (fun i _=>y i)
  let X : Matrix I Unit ℂ := Matrix.of (fun i _=>x i)
  change Function.Surjective (Matrix.fromCols M X).mulVec
  have hY (t : Unit→ℂ) : Y.mulVec t=t ()•y := by
    funext i
    simp [Y,Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
  have hX (t : Unit→ℂ) : X.mulVec t=t ()•x := by
    funext i
    simp [X,Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
  obtain ⟨a,ha⟩ := hy x
  change (Matrix.fromCols M Y).mulVec a=x at ha
  rw [Matrix.fromCols_mulVec,hY] at ha
  have hA : M.mulVec (a ∘ Sum.inl)+a (.inr ())•y=x := ha
  have hat : a (.inr ())≠0 := by
    intro h
    have hh : dotProduct q (M.mulVec (a ∘ Sum.inl))=0 := by
      rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hq,zero_dotProduct]
    rw [h,zero_smul,add_zero] at hA
    exact hqx (hA ▸ hh)
  intro z
  obtain ⟨b,hb⟩ := hy z
  change (Matrix.fromCols M Y).mulVec b=z at hb
  rw [Matrix.fromCols_mulVec,hY] at hb
  have hB : M.mulVec (b ∘ Sum.inl)+b (.inr ())•y=z := hb
  let t := b (.inr ())/a (.inr ())
  have ht : t*a (.inr ())=b (.inr ()) := div_mul_cancel₀ _ hat
  refine ⟨Sum.elim (b ∘ Sum.inl-t•(a ∘ Sum.inl)) (fun _=>t),?_⟩
  rw [Matrix.fromCols_mulVec,hX]
  change M.mulVec (b ∘ Sum.inl-t•(a ∘ Sum.inl))+t•x=z
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,←hA,smul_add,smul_smul,ht]
  rw [←hB]
  abel

/-- The exact block condition, not a formal rank count. If the upper
row is onto and an actual kernel column repairs the lower one, then
the two-row polynomial block is onto. -/
theorem pair_block_surj1405 {I K J L : Type*}
    [Fintype I] [Fintype K] [Fintype J] [Fintype L]
    (H : Matrix I K ℂ) (D : Matrix J K ℂ) (M : Matrix J L ℂ)
    (hH : Function.Surjective H.mulVec) (u : K→ℂ) (hu : H.mulVec u=0)
    (hRepair : Function.Surjective (Matrix.fromCols M (Matrix.of (fun j (_:Unit)=>D.mulVec u j))).mulVec) :
    Function.Surjective (Matrix.fromBlocks H 0 D M).mulVec := by
  intro y
  obtain ⟨a,ha⟩ := hH (y ∘ Sum.inl)
  obtain ⟨b,hb⟩ := hRepair ((y ∘ Sum.inr)-D.mulVec a)
  rw [Matrix.fromCols_mulVec] at hb
  have hCol : (Matrix.of (fun j (_:Unit)=>D.mulVec u j)).mulVec (b ∘ Sum.inr)=
      b (.inr ())•D.mulVec u := by
    funext j
    simp [Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
  rw [hCol] at hb
  refine ⟨Sum.elim (a+b (.inr ())•u) (b ∘ Sum.inl),?_⟩
  rw [Matrix.fromBlocks_mulVec]
  funext j
  rcases j with j|j
  · simp [Matrix.mulVec_add,Matrix.mulVec_smul,ha,hu]
  · change D.mulVec (a+b (.inr ())•u) j + M.mulVec (b ∘ Sum.inl) j=y (.inr j)
    have h := congrFun hb j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.add_apply] at h
    rw [Matrix.mulVec_add,Matrix.mulVec_smul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination h

/-- Conversely one block preimage at upper zero supplies an actual
high kernel and an arbitrary desired lower residual correction. -/
theorem pair_block_preimages1405 {I K J L : Type*}
    [Fintype K] [Fintype L]
    (H : Matrix I K ℂ) (D : Matrix J K ℂ) (M : Matrix J L ℂ)
    (h : Function.Surjective (Matrix.fromBlocks H 0 D M).mulVec) (x : J→ℂ) :
    ∃ u : K→ℂ,∃ v : L→ℂ,H.mulVec u=0 ∧ D.mulVec u+M.mulVec v=x := by
  obtain ⟨z,hz⟩ := h (Sum.elim (fun _=>0) x)
  rw [Matrix.fromBlocks_mulVec] at hz
  refine ⟨z ∘ Sum.inl,z ∘ Sum.inr,?_,?_⟩
  · funext i
    simpa using congrFun hz (.inl i)
  · funext j
    simpa using congrFun hz (.inr j)
#print axioms replace_low_column1405
#print axioms pair_block_surj1405
#print axioms pair_block_preimages1405
end RectangularH3.WidthStep
