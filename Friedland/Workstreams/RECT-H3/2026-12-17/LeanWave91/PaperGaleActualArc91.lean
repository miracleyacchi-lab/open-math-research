import PaperFullPhysicalArc91
import PaperGaleCoordinateRank84

/-! A polynomial section in all actual marked Gale coefficient labels,
realizing a chosen compatible lifted first-order motion. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial
variable {K I E H : Type} [Field K] [Infinite K]
    [Fintype I] [Fintype E] [Fintype H]
variable {J : I → Type} [∀ i, Fintype (J i)]

omit [Infinite K] [Fintype I] [Fintype E] [Fintype H] [∀ i,Fintype (J i)] in
theorem gale_coord_affine91 (b : ∀ i, J i → E → K) (G D : Matrix H I K) (t : K) :
    galeCoord84 b (G+t•D)=galeCoord84 b G+t•galeCoord84 b D := by
  ext i j
  change (G i.1 j.1+t*D i.1 j.1)*b j.1 j.2 i.2 =
    G i.1 j.1*b j.1 j.2 i.2+t*(D i.1 j.1*b j.1 j.2 i.2)
  ring

theorem actual_gale_arc91 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G D : Matrix H I K)
    (hmax : ∀ Q : Matrix H I K, finrank K (LinearMap.range (galeLabels83 Q L)) ≤
      finrank K (LinearMap.range (galeLabels83 G L)))
    (f df : ∀ i, L i) (hf : galeLabels83 G L f=0)
    (hdf : galeLabels83 G L df + galeLabels83 D L f=0) :
    ∃ a : ((Σ i, J i) → K[X]),
      (∀ t : K, galeLabels83 (G+t•D) L
        ((flattenBasis84 L b).symm (fun j => (a j).eval t)) = 0) ∧
      (∀ j, (a j).eval 0 = (flattenBasis84 L b f) j) ∧
      (∀ j, (a j).derivative.eval 0 = (flattenBasis84 L b df) j) := by
  classical
  let v := fun i j => (b i j : E → K)
  let M := galeCoord84 v G
  let N := galeCoord84 v D
  have hr (t : K) : (M+t•N).rank ≤ M.rank := by
    change (galeCoord84 v G+t•galeCoord84 v D).rank ≤ _
    rw [← gale_coord_affine91 v G D, galeCoord_rank84 L b]
    exact (hmax (G+t•D)).trans_eq (galeCoord_rank84 L b G).symm
  have happly (Q : Matrix H I K) (u : ∀ i, L i) :
      galeCoord84 v Q *ᵥ (flattenBasis84 L b u) =
        (fun a : H × E => galeLabels83 Q L u a.1 a.2) :=
    galeCoord_apply84 L b Q u
  have h0 : M *ᵥ (flattenBasis84 L b f)=0 := by
    change galeCoord84 v G *ᵥ _ = 0
    rw [happly G f,hf]
    rfl
  have h1 : M *ᵥ (flattenBasis84 L b df) + N *ᵥ (flattenBasis84 L b f)=0 := by
    change galeCoord84 v G *ᵥ _ + galeCoord84 v D *ᵥ _ = 0
    rw [happly G df,happly D f]
    exact funext fun i => congrFun (congrFun hdf i.1) i.2
  obtain ⟨a,ha,ha0,ha1⟩ := full_physical_kernel_arc91 M N hr
    (flattenBasis84 L b f) (flattenBasis84 L b df) h0 h1
  refine ⟨a,?_,ha0,ha1⟩
  intro t
  have ht := ha t
  let fₜ := (flattenBasis84 L b).symm fun j => (a j).eval t
  have help : flattenBasis84 L b fₜ = (fun j => (a j).eval t) :=
    (flattenBasis84 L b).apply_symm_apply _
  change (galeCoord84 v G+t•galeCoord84 v D) *ᵥ _ = 0 at ht
  rw [← help, ← gale_coord_affine91 v G D, happly (G+t•D) fₜ] at ht
  exact funext fun i => funext fun j => congrFun ht (i,j)

#print axioms actual_gale_arc91
end RectangularH3.Paper
