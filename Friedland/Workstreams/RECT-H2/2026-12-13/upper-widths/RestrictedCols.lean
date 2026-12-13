import RoutedWidth
namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments AlignedSingleProduct ActualSupportRank
  ActualGenericCompletion PolynomialRightChart
open scoped BigOperators
noncomputable section
variable {a g u d n k m : ℕ}
open TriangularRightChart in
theorem sub_nodes (e : Fin m ↪ Fin u)
    (x : Fin u → Fin 4 → ℂ) (z : Fin d → ℂ) (lam : Fin n → ℂ)
    (hx : Function.Injective (TriangularRightChart.nodes x z))
    (hl : ∀ r i,TriangularRightChart.nodes x z r ≠ lam i) :
    Function.Injective (TriangularRightChart.nodes (x ∘ e) z) ∧
      ∀ r i,TriangularRightChart.nodes (x ∘ e) z r ≠ lam i := by
  let v : TriangularRightChart.Nodes (Fin m) (Fin d) → TriangularRightChart.Nodes (Fin u) (Fin d)
    | ⟨.inl b,i⟩ => highNode (e b) i
    | ⟨.inr l,i⟩ => ⟨.inr l,i⟩
  have he : TriangularRightChart.nodes (x ∘ e) z=TriangularRightChart.nodes x z ∘ v := by
    funext r
    rcases r with ⟨_|_,i⟩
    · rfl
    · rfl
  have hi : Function.Injective v := by
    rintro ⟨b|l,i⟩ ⟨c|t,j⟩ h
    · have hb : b=c := e.injective (Sum.inl.inj
        (congrArg (fun s : TriangularRightChart.Nodes (Fin u) (Fin d) => s.1) h))
      subst c
      have hj : i=j := Fin.ext (congrArg (fun s : TriangularRightChart.Nodes (Fin u) (Fin d) => s.2.val) h)
      subst j
      rfl
    · cases h
    · cases h
    · cases h;rfl
  rw [he]
  exact ⟨hx.comp hi,fun r i => hl (v r) i⟩

theorem restrict_rank (L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ)
    (e : Fin m ↪ Fin u) (x : Fin u → Fin 4 → ℂ) (z : Fin d → ℂ)
    (β : Fin m → Fin d → ℂ) (lam : Fin n → ℂ) :
    (rectMatrix (fun i => blocks (L i))
      (fun i => explicitRight (x ∘ e) z β (lam i))).rank ≤
    (rectMatrix (fun i => blocks (L i))
      (fun i => explicitRight x z (Function.extend e β 0) (lam i))).rank := by
  let M := rectMatrix (fun i => blocks (L i))
      (fun i => explicitRight x z (Function.extend e β 0) (lam i))
  let p := fun t : Fin g × Fin m => (t.1,e t.2)
  have he : M.submatrix p id=rectMatrix (fun i => blocks (L i))
      (fun i => explicitRight (x ∘ e) z β (lam i)) := by
    ext r c
    simp [M,rectMatrix,p,explicitRight,e.injective.extend_apply]
  rw [← he]
  exact Matrix.rank_submatrix_le M p id

set_option maxHeartbeats 2000000 in
theorem slots_sub (a g u d n k m : ℕ) (hm : m≤u) (hg : 0<g) (hn₀ : 1≤n)
    (hleft : a*(n-1)≤g*2) (hd : m*n≤d)
    (hk : k≤a*n) (hgk : k≤g) (hr : a*d≤k*m+(4*u+d)) :
    JointWitness.SlotData a g u d := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Fin k ↪ Fin a × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using hk)
  obtain ⟨f₀⟩ : Nonempty (Fin k ↪ Fin g) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hgk)
  obtain ⟨sub⟩ : Nonempty (Fin m ↪ Fin u) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hm)
  obtain ⟨slot⟩ : Nonempty (Fin m × Fin n ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using hd)
  let lam : Fin n → ℂ := fun i => (i.val : ℂ)+1
  have hi : Function.Injective lam := by
    intro i j he
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val:ℂ)+1=(j.val:ℂ)+1 from he)
  have hn (i) : lam i≠0 := by
    unfold lam
    exact_mod_cast Nat.succ_ne_zero i.val
  let N := TriangularRightChart.Nodes (Fin u) (Fin d)
  obtain ⟨v,hv,hv0,hvl⟩ := JointEvaluationChart.extend_nodes (J:=N) lam hi hn
  let y : N → ℂ := fun i => v (.inr i)
  let x := fun (b : Fin u) (i : Fin 4) => y (TriangularRightChart.highNode b i)
  let z := fun (l : Fin d) => y (TriangularRightChart.lowNode l)
  have e : TriangularRightChart.nodes x z=y := by
    funext t
    rcases t with ⟨b|l,j⟩
    · rfl
    · have hj : j=0 := Subsingleton.elim (α:=Fin 1) _ _
      subst j
      rfl
  have hx : Function.Injective (TriangularRightChart.nodes x z) := by
    rw [e]
    intro i j hij
    exact Sum.inr.inj (hv hij)
  have hz (t) : TriangularRightChart.nodes x z t ≠ 0 := by
    rw [e]
    exact hv0 _
  have hl (t i) : TriangularRightChart.nodes x z t≠lam i := by
    rw [e]
    intro he
    have h' := hv (show v (.inr t)=v (.inl i) from he.trans (hvl i).symm)
    cases h'
  obtain ⟨hx',hl'⟩ := sub_nodes sub x z lam hx hl
  obtain ⟨L,hrank⟩ := rows_of_injection e₀ f₀ _ (separated_rows slot lam hi hn (x ∘ sub) z hx' hl')
  have hrr := hrank.trans (restrict_rank L sub x z (reserve slot) lam)
  obtain ⟨p,hreg,he⟩ := simultaneous x z (Function.extend sub (reserve slot) 0) lam hx hz hl
  refine ⟨n,lam,hi,hn,L,hn₀,hg,hleft,p,hreg,?_⟩
  have hh := projected_dimension L lam p
  have eq : (fun i => across (actualPoleMoment (paths (Fin u) (Fin d)) p (lam i))) =
      (fun i => explicitRight x z (Function.extend sub (reserve slot) 0) (lam i)) := funext he
  simp only [actualMatrix,eq,Fintype.card_fin] at hh
  rw [← nullity,nodes]
  omega
end
end ResearchVerification.Friedland.RectH2.PoleCompression
