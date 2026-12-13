import Allocated
import ThreePoles

namespace ResearchVerification.Friedland.RectH2.PoleCompression
open Matrix WeightedMoments AlignedSingleProduct
open scoped Nat BigOperators
noncomputable section

def LeftChannels (a g u d n : ℕ) : Prop :=
  ∃ chan : Fin a × Fin n ↪ Fin g, ∃ lam : Fin n → ℂ,
    Function.Injective lam ∧ (∀ i,lam i≠0) ∧
  ∃ L : Fin n → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ,
    LeftOpen (B:=Fin u) (D:=Fin d) L lam ∧ Routed chan L

theorem of_channels (a g u d n : ℕ) (hd : u*(n+1)≤d)
    (hr : a*d≤a*n*u+(4*u+d)) (h : LeftChannels a g u d n) : ChartData a g u d := by
  classical
  obtain ⟨chan,lam,hi,hn,L,ho,hL⟩ := h
  obtain ⟨slot⟩ : Nonempty (Fin u × Fin (n+1) ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using hd)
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
  exact ⟨n,lam,hi,hn,L,ho,x,z,place slot,hx,hz,hl,hr.trans (Nat.add_le_add_right
    (separated_rank chan slot L hL lam hi hn x z hx hl) _)⟩

theorem penultimate_rank (b : ℕ) (hb : 5 ≤ b) : expected b (2*b-4)=2*b-2 := by
  rw [expected_eq]
  have he : 2*b-4+4=2*b := by omega
  have h₁ : 2*b-2+2=2*b := by omega
  have h₂ : 2*b-3+3=2*b := by omega
  have hpos : 0 < b+(2*b-4)+1 := by omega
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hpos).mpr
    nlinarith only [he,h₁,congrArg (fun z => z*b) he,congrArg
      (fun z => z*(b+(2*b-4)+1)) h₁]
  · by_contra! hn
    have hh : 3*b*(2*b-4) ≤ (b+(2*b-4)+1)*(2*b-3) :=
      (ceilDiv_le_iff_le_mul hpos).mp (by omega)
    nlinarith only [hb,he,h₂,hh,congrArg (fun z => z*b) he,congrArg
      (fun z => z*(b+(2*b-4)+1)) h₂]

theorem penultimate (b : ℕ) (hb : 13≤b)
    (h : LeftChannels 2 (b-6) 2 (2*b-10) ((b-6)/2)) :
    BoundedWitness b (2*b-4) (expected b (2*b-4)) := by
  rw [penultimate_rank b (by omega)]
  apply bounded_of_complex
  apply OrderedPathWitness.full_owner_witness
  exact of_rank 2 (b-6) 2 (2*b-10) _ _ _ _ le_rfl (by omega) (by omega) (by omega)
    (by omega) (of_channels _ _ _ _ _ (by omega) (by omega) h)

open LocalParameters PartialTangent DenseSupportWitness OrderedPathWitness
  BinaryDetector DirectCapacity SelectedPole JointWitness
def Offers (a g u d : ℕ) :=
  ChartData a g u d ∨ ScaledData a g u d ∨
    ∃ n, u*(n+1)≤d ∧ a*d≤a*n*u+(4*u+d) ∧ LeftChannels a g u d n

theorem use_offer (a g u d : ℕ) (h : Offers a g u d) : ReducedData a g u d := by
  apply of_chart
  rcases h with h|h|⟨n,h₁,h₂,h⟩
  · exact h
  · exact realize _ _ _ _ h
  · exact of_channels _ _ _ _ n h₁ h₂ h
def Provided (b T q p : ℕ) : Prop :=
  Offers (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat

theorem exact_of_explicit
    (higher:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c→EqualResidual b c→OverCapacity b c →
      ¬ Short b c→ ComplexWitness b c (expected b c))
    (binary:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c→EqualResidual b c→OverCapacity b c →
      Short b c→expected b c < cost b c (expected b c) (expected b c) →
      Provided b c (expected b c) (expected b c))
    (narrow:∀ b T q p:ℕ, NarrowChart b T q p →
       Unbalanced T p→(p:ℤ)<a0 b q*D T p→Provided b T q p):H2Exact := by
  apply exact_of_reduced higher
  · intro b c hb hs hc ho h₁ h₂ h₃ h₄ h₅
    exact use_offer _ _ _ _ (binary b c hb hs hc ho h₁ h₂ h₃ h₄ h₅)
  · intro b T q p h hu h₁
    exact use_offer _ _ _ _ (narrow b T q p h hu h₁)
end
end ResearchVerification.Friedland.RectH2.PoleCompression
