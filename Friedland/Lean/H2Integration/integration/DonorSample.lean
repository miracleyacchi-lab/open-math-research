import PinnedOpen

namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments AlignedSingleProduct PoleRepairLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {B L : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
variable {J : B → Type} [∀ b,Fintype (J b)]

abbrev Slot (J : B → Type) := Σ b, Fin 2 ⊕ J b
def key (t : Slot J) : Fin 2 ⊕ Sigma J :=
  Sum.elim Sum.inl (fun j => Sum.inr ⟨t.1,j⟩) t.2

def directions (idx : ∀ b,J b → Fin 5) (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) :=
  mixture (nodes x z) u (fun q => residue (x q.1) (idx q.1 q.2))

def donorAt (idx : ∀ b,J b → Fin 5) (n : Nodes B L) : Prop :=
  ∃ b j,n=highNode b (idx b j)

def prescribed (p : L → ∀ b,Fin 2 ⊕ J b → ℂ) (i : Fin 2 ⊕ Sigma J) :
    Matrix L (Input (lengths (B:=B) (L:=L))) ℂ :=
  fun l a => Sum.elim (TriangularRightChart.leftArrays p i l) (fun _ => 0) a.1

omit [∀ b,Fintype (J b)] [Fintype B] [Fintype L] in
theorem delta (idx : ∀ b,J b → Fin 5) (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) (hx : Function.Injective (nodes x z))
    (hu : ∀ b j,x b (idx b j)=u (.inr ⟨b,j⟩)) (b : B) (j : J b) (n : Nodes B L) :
    directions idx x z u (.inr ⟨b,j⟩) n =
      if n=highNode b (idx b j) then residue (x b) (idx b j) else 0 := by
  classical
  have e : u (.inr ⟨b,j⟩)=nodes x z (highNode b (idx b j)) := (hu b j).symm
  simp only [directions,mixture,Sum.elim_inr,e,hx.eq_iff]

omit [∀ b,Fintype (J b)] in
theorem sample_column (idx : ∀ b,J b → Fin 5) (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) (hx : Function.Injective (nodes x z))
    (hn : ∀ n,nodes x z n≠0) (hu : ∀ b j,x b (idx b j)=u (.inr ⟨b,j⟩))
    (beta : B → L → Fin 2 → ℂ) (V : Matrix (Nodes B L) (Nodes B L) ℂ) (b : B) (i : Fin 2 ⊕ J b) (n : Nodes B L) :
    (V*sample (Sigma.fst : Slot J → B) (directions idx x z u ∘ key)
      (chart x z beta)) n ⟨b,i⟩ =
      jointColumn x z beta V (fun i => u (.inl i)) idx b i n := by
  classical
  cases i with
  | inl i => rfl
  | inr j =>
    have he : chart x z beta (highNode b (idx b j)) (highNode b 1) = 1 := by
      change (if b=b then (1:ℂ) else 0)*(x b (idx b j))⁻¹*x b (idx b j)^((1 : Fin 5).val)=1
      simp [show x b (idx b j)≠0 from hn (highNode b (idx b j))]
    rw [Matrix.mul_apply,Finset.sum_eq_single (highNode b (idx b j))]
    · simp [sample,key,delta idx x z u hx hu,he,jointColumn]
    · intro m _ hm
      simp [sample,key,delta idx x z u hx hu,hm]
    · simp

theorem fit_sample (idx : ∀ b,J b → Fin 5) (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) (hx : Function.Injective (nodes x z))
    (hn : ∀ n,nodes x z n≠0) (hu : ∀ b j,x b (idx b j)=u (.inr ⟨b,j⟩))
    (l₀ : L) (hc : CanSet idx x z (fun i => u (.inl i)))
    [DecidablePred (donorAt (L:=L) idx)] :
    PinnedChart (donorAt idx) (nodes x z) (Sigma.fst : Slot J → B) (directions idx x z u ∘ key) := by
  classical
  obtain ⟨beta,V,hV,hset⟩ := hc
  let a : Params B L → ℂ := fun q => weights beta q.1 q.2
  have e : pin (donorAt idx) a = weights beta := by
    funext n g
    by_cases h : donorAt idx n
    · obtain ⟨b,j,rfl⟩ := h
      have hd : donorAt (L:=L) idx (highNode b (idx b j)) := ⟨b,j,rfl⟩
      rw [pin,if_pos hd]
      cases g with
      | inl c => by_cases he : b=c <;> simp [weights,highNode,he,Ne.symm]
      | inr l => simp [weights,highNode]
    · simp [pin,h,a]
  have he : (pinPoly (nodes x z) (donorAt idx)).map (MvPolynomial.eval a) = chart x z beta := by
    rw [eval_pinPoly,e]; rfl
  let W := V*sample (Sigma.fst : Slot J → B) (directions idx x z u ∘ key) (chart x z beta)
  have h (M : Matrix L (Slot J) ℂ) :
      ∃ F : Reader B L, Fixed F ∧ ∀ l t,(F*W) (lowRow l) t=M l t := by
    obtain ⟨F,h0,h1,h2,h3,h4⟩ := hset (fun l b i => M l ⟨b,i⟩)
    refine ⟨F,⟨h0,h1,h2,h3⟩,?_⟩
    rintro l ⟨b,i⟩
    rw [Matrix.mul_apply]
    simp only [W,sample_column idx x z u hx hn hu]
    exact h4 l b i
  obtain ⟨H,hH,hW⟩ := correction l₀ W h
  apply pinned_open _ _ _ _ hx hn a V _ H hH
  · rw [he]; exact hW
  · rw [he]; exact hV

#print axioms sample_column
#print axioms fit_sample
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
