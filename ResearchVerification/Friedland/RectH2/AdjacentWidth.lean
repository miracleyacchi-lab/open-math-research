import ResearchVerification.Friedland.RectH2.SharedColumnOpen
import ResearchVerification.Friedland.RectH2.AdjacentSeeds

/-! Pinned c8501590fc9141b0284fc1a4922fe5e88107041e,
common-column-amplification/PROOF.md §2, first axis a=3.
Partition the second and private third axes into 2-planes and at
most one 3-plane, with one shared third coordinate. The point
counts are 3 and 5 respectively. Use the original D2, D3, X22,
X32 and its transpose X23. This covers every adjacent width,
not an extrapolation from the finite seed calculations. -/
namespace ResearchVerification.Friedland.RectH2.AdjacentWidth

open scoped BigOperators
open Matrix AdjacentCross

/-- Reindex axes and points, preserving the common factor witness. -/
theorem reindex_span {I J K R J' K' R' : Type}
    [Fintype R] [Fintype R']
    (eJ : J' ≃ J) (eK : K' ≃ K) (eR : R' ≃ R)
    (h : ActualSpan I J K R) : ActualSpan I J' K' R' := by
  obtain ⟨X,Y,Z,hspan⟩ := h
  refine ⟨X ∘ eR,fun t j => Y (eR t) (eJ j),
    fun t k => Z (eR t) (eK k),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := hspan
    (fun i j k => T i (eJ.symm j) (eK.symm k))
  refine ⟨u ∘ eR,fun t j => v (eR t) (eJ j),
    fun t k => w (eR t) (eK k),?_⟩
  intro i j k
  have H := ht i (eJ j) (eK k)
  simp only [Equiv.symm_apply_apply] at H
  exact H.trans (eR.sum_comp (fun t =>
    u t i*(Y t (eJ j)*Z t (eK k))+
    X t i*(v t (eJ j)*Z t (eK k))+
    X t i*(Y t (eJ j)*w t (eK k)))).symm

/-- The original X23 is X32 with the second and third axes
and the two point groups exchanged. No additional finite search. -/
theorem cross_swap {I J K R S : Type}
    [Fintype J] [Fintype K] [Fintype R] [Fintype S]
    [DecidableEq J] [DecidableEq K]
    (h : CrossSpan I J K R S) : CrossSpan I K J S R := by
  obtain ⟨x,y,x',z,hs⟩ := h
  refine ⟨x',z,x,y,?_⟩
  intro T
  obtain ⟨v,hv⟩ := hs (fun q => T (q.1,q.2.2,q.2.1))
  let e : CrossCol K J S R ≃ CrossCol J K R S := Equiv.sumComm _ _
  refine ⟨v ∘ e,?_⟩
  funext q
  rcases q with ⟨i,k,j⟩
  have H := congrFun hv (i,j,k)
  change (∑ c : CrossCol J K R S,
    crossMatrix x y x' z (i,j,k) c*v c)=T (i,k,j) at H
  change (∑ c : CrossCol K J S R,
    crossMatrix x' z x y (i,k,j) c*v (e c))=T (i,k,j)
  calc
    _ = ∑ c : CrossCol K J S R,
        crossMatrix x y x' z (i,j,k) (e c)*v (e c) := by
      apply Finset.sum_congr rfl
      intro c _
      rcases c with ⟨t,l⟩|⟨t,l⟩ <;> rfl
    _ = ∑ c : CrossCol J K R S,
        crossMatrix x y x' z (i,j,k) c*v c :=
      e.sum_comp (fun c => crossMatrix x y x' z (i,j,k) c*v c)
    _ = T (i,k,j) := H

abbrev Blocks (n e : ℕ) := Fin n ⊕ Fin e

def width {n e : ℕ} : Blocks n e → ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 3)

def points {n e : ℕ} : Blocks n e → ℕ :=
  Sum.elim (fun _ => 3) (fun _ => 5)

abbrev Axis {n e : ℕ} (g : Blocks n e) := Fin (width g)
abbrev Labels {n e : ℕ} (g : Blocks n e) := Fin (points g)

theorem width_card (n e : ℕ) :
    Fintype.card (Sigma (fun g : Blocks n e => Axis g))=2*n+3*e := by
  classical
  simp [Fintype.card_sigma,Fintype.sum_sum_type,width,Nat.mul_comm]

theorem points_card (n e : ℕ) :
    Fintype.card (Sigma (fun g : Blocks n e => Labels g))=3*n+5*e := by
  classical
  simp [Fintype.card_sigma,Fintype.sum_sum_type,points,Nat.mul_comm]

/-- D2 and D3, with the common coordinate a singleton. -/
theorem diagonal (n e : ℕ) (g : Blocks n e) :
    ActualSpan (Fin 3) (Axis g) (Axis g ⊕ Unit) (Labels g) := by
  classical
  rcases g with i|i
  · change ActualSpan (Fin 3) (Fin 2) (Fin 2 ⊕ Unit) (Fin 3)
    let eq : Fin 2 ⊕ Unit ≃ Fin 3 :=
      Fintype.equivOfCardEq (by simp)
    exact reindex_span (Equiv.refl _) eq (Equiv.refl _)
      (AdjacentPlane.plane_diagonal 3)
  · change ActualSpan (Fin 3) (Fin 3) (Fin 3 ⊕ Unit) (Fin 5)
    let eq : Fin 3 ⊕ Unit ≃ Fin 4 :=
      Fintype.equivOfCardEq (by simp)
    exact reindex_span (Equiv.refl _) eq (Equiv.refl _)
      AdjacentSeeds.triple_diagonal

/-- X22, X32 and X23 exhaust the distinct blocks; two different
triple blocks are impossible by the original odd-width partition. -/
theorem cross (n e : ℕ) (he : e ≤ 1) (g h : Blocks n e)
    (hne : g≠h) :
    CrossSpan (Fin 3) (Axis g) (Axis h) (Labels g) (Labels h) := by
  classical
  rcases g with i|i <;> rcases h with j|j
  · exact plane_cross_three
  · exact cross_swap AdjacentSeeds.triple_plane_cross
  · exact AdjacentSeeds.triple_plane_cross
  · have hij : i=j := by
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    exact (hne (congrArg Sum.inr hij)).elim

/-- Apply the original shared-column amplification with the exact
dimensions and actual owner-label count. -/
theorem block_span (n e : ℕ) (he : e ≤ 1) :
    ComplexWitness (2*n+3*e) (2*n+3*e+1) (3*n+5*e) := by
  classical
  have hs := SharedColumnOpen.amplify
    (G:=Blocks n e) (I:=Fin 3) (S:=Unit)
    (B:=fun g => Axis g) (C:=fun g => Axis g)
    (R:=fun g => Labels g) (diagonal n e) (cross n e he)
  let eJ : Fin (2*n+3*e) ≃ Sigma (fun g : Blocks n e => Axis g) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,width_card])
  let eK : Fin (2*n+3*e+1) ≃
      (Sigma (fun g : Blocks n e => Axis g)) ⊕ Unit :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sum,width_card]; simp)
  let eR : Fin (3*n+5*e) ≃ Sigma (fun g : Blocks n e => Labels g) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,points_card])
  exact reindex_span eJ eK eR hs

/-- Every adjacent format with first axis 3: b=2n+3e where e is
0 or 1. The original rank is exactly 3n+5e, with no extra labels. -/
theorem adjacent_complex (b : ℕ) (hb : 3 ≤ b) :
    ComplexWitness b (b+1) (expected b (b+1)) := by
  let e := b%2
  let n := (b-3*e)/2
  have he : e ≤ 1 := by dsimp [e]; omega
  have hb' : b=2*n+3*e := by dsimp [n,e]; omega
  have hr : expected b (b+1)=3*n+5*e := by
    rw [AdjacentPlane.adjacent_rank]
    omega
  have hs := block_span n e he
  rw [← hb',← hr] at hs
  exact hs

/-- Literal official finite-grid witness for all adjacent widths. -/
theorem adjacent_exact (b : ℕ) (hb : 3 ≤ b) :
    BoundedWitness b (b+1) (expected b (b+1)) :=
  bounded_of_complex (adjacent_complex b hb)

#print axioms reindex_span
#print axioms cross_swap
#print axioms width_card
#print axioms points_card
#print axioms diagonal
#print axioms cross
#print axioms block_span
#print axioms adjacent_complex
#print axioms adjacent_exact
end ResearchVerification.Friedland.RectH2.AdjacentWidth
