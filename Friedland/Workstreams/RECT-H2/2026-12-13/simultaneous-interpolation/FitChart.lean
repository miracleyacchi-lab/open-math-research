import AtPoint
import LeftRead

namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments
open scoped BigOperators
noncomputable section
variable {B L I : Type} [Fintype B] [Fintype L] [Fintype I]
 [DecidableEq B] [DecidableEq L] [DecidableEq I]
abbrev Out (B L : Type) := Output (lengths (B:=B) (L:=L))
abbrev Reader (B L : Type) := Matrix (Out B L) (Nodes B L) ℂ

def Fixed (F : Reader B L) : Prop :=
  (∀ o i,F o (colIndex lengths 1 i)=0) ∧
  (∀ o i,F o (oneIndex lengths 1 i)=0) ∧
  (∀ o i,F o (rowIndex lengths 1 (low lengths i))=if o=low lengths i then 1 else 0) ∧
  (∀ o i,F o (rowIndex lengths 1 (high lengths i))=if o=high lengths i then 1 else 0)

def KernelColumns (H : Matrix I (Nodes B L) ℂ) : Prop :=
  (∀ j i,H j (colIndex lengths 1 i)=0) ∧
  (∀ j i,H j (oneIndex lengths 1 i)=0) ∧
  (∀ j i,H j (rowIndex lengths 1 (low lengths i))=0) ∧
  (∀ j i,H j (rowIndex lengths 1 (high lengths i))=0)

omit [Fintype I] in
theorem correction (l : L) (W : Matrix (Nodes B L) I ℂ)
    (h : ∀ M : Matrix L I ℂ, ∃ F : Reader B L, Fixed F ∧
      ∀ t i, (F*W) (lowRow t) i=M t i) :
    ∃ H : Matrix I (Nodes B L) ℂ, KernelColumns H ∧ H*W=1 := by
  classical
  obtain ⟨F,hF,h₀⟩ := h 0
  let T : I → Matrix L I ℂ := fun i _ j => if i=j then 1 else 0
  choose S hs hh using fun i => h (T i)
  let H : Matrix I (Nodes B L) ℂ := fun i v => S i (lowRow l) v - F (lowRow l) v
  refine ⟨H,⟨?_,?_,?_,?_⟩,?_⟩
  · intro j i; simp only [H,(hs j).1,hF.1,sub_self]
  · intro j i; simp only [H,(hs j).2.1,hF.2.1,sub_self]
  · intro j i; simp only [H,(hs j).2.2.1,hF.2.2.1,sub_self]
  · intro j i; simp only [H,(hs j).2.2.2,hF.2.2.2,sub_self]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [H,sub_mul,Finset.sum_sub_distrib]
    change (S i*W) (lowRow l) j-(F*W) (lowRow l) j=_
    rw [hh,h₀,Matrix.zero_apply,sub_zero,Matrix.one_apply]

def Wsample (x : Nodes B L → ℂ) (lam : I → ℂ)
    (E : Matrix (Nodes B L) (Nodes B L) ℂ) : Matrix (Nodes B L) (B × I) ℂ :=
  fun v t => (x v-lam t.2)⁻¹ * E v (highNode t.1 1)

omit [Fintype I] [DecidableEq I] in
theorem read_as_mul (x : Nodes B L → ℂ) (lam : I → ℂ)
    (F : Reader B L) (V E : Matrix (Nodes B L) (Nodes B L) ℂ) (o : Out B L) (b : B) (i : I) :
    (F*(V*Wsample x lam E)) o (b,i) =
      (F*V*diagonal (fun v => (x v-lam i)⁻¹)*E) o (highNode b 1) := by
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Wsample,Matrix.mul_diagonal,mul_assoc]

set_option maxHeartbeats 900000 in
theorem sample_read {n : ℕ} (hn : 1 ≤ n)
    (slots : Fintype.card B * (n-1) ≤ Fintype.card L * 2)
    (l₀ : L)
    (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (hx : ∀ b, Function.Injective (x b))
    (hz : Function.Injective (fun u : L × Fin 2 => z u.1 u.2))
    (hx0 : ∀ b i,x b i≠0) (hz0 : ∀ l i,z l i≠0) (hxz : ∀ b k l i,x b k≠z l i)
    (lam : Fin n → ℂ) (hi : Function.Injective lam) (hl : ∀ i,lam i≠0)
    (hxl : ∀ b k i,x b k≠lam i) (hzl : ∀ l j i,z l j≠lam i) :
    ∃ beta : B → L → Fin 2 → ℂ, ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,
      V*chart x z beta=1 ∧
      let W := V*Wsample (nodes x z) lam (chart x z beta)
      (∃ H : Matrix (B × Fin n) (Nodes B L) ℂ, KernelColumns H ∧ H*W=1) ∧
      ∀ M : Matrix L (B × Fin n) ℂ, ∃ F : Reader B L, Fixed F ∧ ∀ t i,(F*W) (lowRow t) i=M t i := by
  obtain ⟨beta,V,hV,h⟩ := simultaneous_read hn slots x z hx hz hx0 hz0 hxz lam hi hl hxl hzl
  let W := V*Wsample (nodes x z) lam (chart x z beta)
  have he : ∀ M : Matrix L (B × Fin n) ℂ, ∃ F : Reader B L,
      Fixed F ∧ ∀ t i,(F*W) (lowRow t) i=M t i := by
    intro M
    obtain ⟨F,h₁,h₂,h₃,h₄,h₅⟩ := h (fun l b j => M l (b,j))
    refine ⟨F,⟨h₁,h₂,h₃,h₄⟩,?_⟩
    intro t i
    rcases i with ⟨b,j⟩
    unfold W
    rw [read_as_mul]
    specialize h₅ t b j
    rw [Matrix.mul_apply] at h₅ ⊢
    exact h₅
  exact ⟨beta,V,hV,correction l₀ W he,he⟩

end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
