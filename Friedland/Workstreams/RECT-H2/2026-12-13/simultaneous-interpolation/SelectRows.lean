import PartialRows
import FreeSlots
namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix Module WeightedMoments AlignedSingleProduct ActualSupportRank
  ActualGenericCompletion PolynomialRightChart
open scoped BigOperators
noncomputable section
variable {a g u d n k : ℕ}

theorem rows_of_injection (e : Fin k ↪ Fin a × Fin n) (f : Fin k ↪ Fin g)
    (N : Fin n → Matrix (Fin d) (Fin u) ℂ) (hi : LinearIndependent ℂ (allRows a n N).row) :
    ∃ L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ,
      k*u ≤ (rectMatrix (fun i => blocks (L i)) N).rank := by
  classical
  let M := fun (i : Fin n) (j : Fin k) (q : Input (paths (Fin a) (Fin g))) =>
    if i=(e j).2 ∧ Sum.inl (e j).1=q.1 then (1:ℂ) else 0
  let L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ :=
    fun i => Function.extend f (M i) 0
  let S := rectMatrix (fun i => blocks (L i)) N
  let p := fun t : Fin k × Fin u => (f t.1,t.2)
  let v := fun t : Fin k × Fin u => (e t.1,t.2)
  have hv : Function.Injective v := by
    intro x y h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun t : (Fin a × Fin n) × Fin u => t.2) h)
  have he : (S.submatrix p id).row=(allRows a n N).row ∘ v := by
    funext r c
    simp [Matrix.row,S,rectMatrix,allRows,p,v,blocks,highInput,L,M,f.injective.extend_apply]
    rfl
  have hr : LinearIndependent ℂ (S.submatrix p id).row := by
    rw [he]
    exact hi.comp v hv
  have h := Matrix.rank_submatrix_le S p id
  rw [hr.rank_matrix] at h
  exact ⟨L,by simpa only [Fintype.card_prod,Fintype.card_fin] using h⟩

set_option maxHeartbeats 2000000 in
theorem slots_for (a g u d n k : ℕ) (hg : 0<g) (hn₀ : 1≤n)
    (hleft : a*(n-1)≤g*2) (hd : u*n≤d)
    (hk : k≤a*n) (hgk : k≤g) (hr : a*d≤k*u+(4*u+d)) :
    JointWitness.SlotData a g u d := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Fin k ↪ Fin a × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using hk)
  obtain ⟨f₀⟩ : Nonempty (Fin k ↪ Fin g) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hgk)
  obtain ⟨slot⟩ : Nonempty (Fin u × Fin n ↪ Fin d) :=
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
  obtain ⟨L,hrank⟩ := rows_of_injection e₀ f₀ _ (separated_rows slot lam hi hn x z hx hl)
  obtain ⟨p,hreg,he⟩ := simultaneous x z (reserve slot) lam hx hz hl
  refine ⟨n,lam,hi,hn,L,hn₀,hg,hleft,p,hreg,?_⟩
  have hh := projected_dimension L lam p
  have eq : (fun i => across (actualPoleMoment (paths (Fin u) (Fin d)) p (lam i))) =
      (fun i => explicitRight x z (reserve slot) (lam i)) := funext he
  simp only [actualMatrix,eq,Fintype.card_fin] at hh
  rw [← nullity,nodes]
  omega
end
end ResearchVerification.Friedland.RectH2.PoleCompression
