import PaperGaleLiftRank83
import PaperJetMatrix83
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The block-column coordinate matrix of the actual fixed-mark Gale map. -/
namespace RectangularH3.Paper
open Matrix Polynomial Module
open scoped Polynomial Matrix BigOperators
variable {K I E H : Type*} [Field K] [Fintype I] [Fintype E]
variable {J : I → Type*} [∀ i, Fintype (J i)]

def galeCoord84 (b : ∀ i, J i → E → K) (G : Matrix H I K) :
    Matrix (H × E) (Σ i, J i) K :=
  Matrix.of fun a d => G a.1 d.1 * b d.1 d.2 a.2

omit [Fintype E] in
theorem galeCoord_apply84 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G : Matrix H I K) (u : ∀ i, L i) :
    (galeCoord84 (fun i j => (b i j : E → K)) G).mulVec (fun d => (b d.1).repr (u d.1) d.2) =
      fun a : H × E => galeLabels83 G L u a.1 a.2 := by
  classical
  funext a
  change ∑ d : (Σ i, J i),
    (G a.1 d.1 * (b d.1 d.2 : E → K) a.2) * (b d.1).repr (u d.1) d.2 =
    (∑ i, G a.1 i • (u i : E → K)) a.2
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hi := congrArg (fun x : L i => (x : E → K) a.2) ((b i).sum_repr (u i))
  have hv : (∑ j, (b i).repr (u i) j * (b i j : E → K) a.2) = (u i : E → K) a.2 := by
    simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] using hi
  rw [← hv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def galePolynomial84 (b : ∀ i, J i → E → K) (G D : Matrix H I K) :
    Matrix (H × E) (Σ i, J i) K[X] :=
  affineMat83 (galeCoord84 b G) (galeCoord84 b D)

omit [Fintype I] [Fintype E] [∀ i, Fintype (J i)] in
theorem gale_polynomial_jets84 (b : ∀ i, J i → E → K) (G D : Matrix H I K) :
    jet0Mat83 (galePolynomial84 b G D) = galeCoord84 b G ∧
      jet1Mat83 (galePolynomial84 b G D) = galeCoord84 b D :=
  affine_jets83 _ _

#print axioms galeCoord_apply84
#print axioms gale_polynomial_jets84
end RectangularH3.Paper
