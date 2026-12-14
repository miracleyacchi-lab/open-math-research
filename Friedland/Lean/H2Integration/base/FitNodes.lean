import SampleOpen
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments AlignedSingleProduct
noncomputable section
variable {B L I : Type} [Fintype B] [Fintype L] [Fintype I]
 [DecidableEq B] [DecidableEq L] [DecidableEq I]

set_option maxHeartbeats 1200000 in
theorem fit_nodes {n : ℕ} (hn : 1 ≤ n)
    (slots : Fintype.card B * (n-1) ≤ Fintype.card L * 2) (l₀ : L)
    (r : Nodes B L → ℂ) (hr : Function.Injective r) (hr₀ : ∀ t,r t≠0)
    (lam : Fin n → ℂ) (hi : Function.Injective lam) (hl : ∀ i,lam i≠0)
    (hrl : ∀ i t,r t≠lam i) : VariableChart r lam := by
  let x := fun b k => r (highNode b k)
  let z := fun l k => r (lowNode l k)
  have e : nodes x z=r := by
    funext t
    rcases t with ⟨_|_,j⟩ <;> rfl
  have hx (b) : Function.Injective (x b) := by
    intro i j h
    exact Fin.ext (congrArg (fun p : Nodes B L => p.2.val) (hr h))
  have hz : Function.Injective (fun u : L × Fin 2 => z u.1 u.2) := by
    intro u v h
    refine Prod.ext ?_ ?_
    · exact Sum.inr.inj (congrArg (fun p : Nodes B L => p.1) (hr h))
    · exact Fin.ext (congrArg (fun p : Nodes B L => p.2.val) (hr h))
  have hxz (b k l j) : x b k ≠ z l j := by
    intro h
    have hh : (Sum.inl b : B ⊕ L)=.inr l := congrArg (fun p : Nodes B L => p.1) (hr h)
    cases hh
  obtain ⟨beta,V,hV,⟨H,hc,hp⟩,_⟩ := sample_read hn slots l₀ x z hx hz
    (fun _ _ => hr₀ _) (fun _ _ => hr₀ _) hxz lam hi hl
    (fun _ _ i => hrl i _) (fun _ _ i => hrl i _)
  refine sample_open r lam hr hr₀ (fun q => weights beta q.1 q.2) V ?_ H hc ?_
  · rw [eval_evalPoly,← e]; exact hV
  · rw [eval_evalPoly,← e]; exact hp

def extractRows (r : Nodes B L → ℂ) (lam : I → ℂ) (α : Nodes B L → B ⊕ L → ℂ)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ) (F : Reader B L) :
    I → Matrix L (Input (lengths (B:=B) (L:=L))) ℂ :=
  fun i => ((F*V)*diagonal (fun n => (r n-lam i)⁻¹)*columns lengths 1 r α).submatrix lowRow id

omit [Fintype I] [DecidableEq I] in
theorem extract_fit (r : Nodes B L → ℂ) (lam : I → ℂ) (α : Nodes B L → B ⊕ L → ℂ)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (h : ∀ M : Matrix (Out B L) (B × I) ℂ, ∃ F : Reader B L, Fixed F ∧
      F*(V*Wsample r lam (evaluation lengths 1 r α))=M)
    (L₁ : I → Matrix L (Input (lengths (B:=B) (L:=L))) ℂ) :
    ∃ F : Reader B L, Fixed F ∧ extractRows r lam α V F=L₁ := by
  let M : Matrix (Out B L) (B × I) ℂ :=
    fun o t => Sum.elim (fun _ => 0) (fun l => L₁ t.2 l (highInput t.1)) o.1
  obtain ⟨F,hF,hm⟩ := h M
  refine ⟨F,hF,?_⟩
  funext i
  ext l k
  rcases k with ⟨b|u,j⟩
  · have hj : j=(0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    have e : (F*(V*Wsample r lam (evaluation lengths 1 r α))) (lowRow l) (b,i)=M (lowRow l) (b,i) := by rw [hm]
    rw [read_as_mul, Matrix.mul_apply] at e
    unfold extractRows
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    exact e
  · exact Fin.elim0 j
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
