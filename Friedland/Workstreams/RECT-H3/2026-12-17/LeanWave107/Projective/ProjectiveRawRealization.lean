import ProjectiveNoListRaw
import ProjectiveOntoUpgrade
import ProjectiveSlots
/-! Realize the prescribed NoList data in the actual quotient and selected
basis, with the receiving output indexed by none. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
universe uO
variable {K H J L : Type*} {O₀ : Type uO} [Field K] [Fintype H] [Fintype J]
  [Fintype L] [Fintype O₀] [DecidableEq H] [DecidableEq J] [DecidableEq L]
  {A P T : J → Type*} {B U : J → Type uO} [∀ j, Fintype (A j)] [∀ j, Fintype (P j)]
  [∀ j, Fintype (T j)] [∀ j, Fintype (B j)] [∀ j, Fintype (U j)]
  {D : Option J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem recv_identity_chart
    (eb : ∀ j,OwnerAt U B O₀ j ⊕ D j ≃ Axis (Option H) L)
    (M : Option J → Matrix (Option H ⊕ L) (Option H ⊕ L) K)
    (F : Matrix (D none) (Option H ⊕ L) K)
    (hM : ∀ d z, M none (eb none (.inr d)) z = F d z) :
    recv (chartSelector eb (fun _ => 1) * blockDiagonal M) none = slice F := by
  have hh : recv (chartSelector eb (fun _ => 1)) none =
      of (fun d z => if (eb none (.inr d),none) = z then (1:K) else 0) := by
    ext d ⟨z,j⟩
    cases j <;> simp [recv,chartSelector,eq_comm]
  rw [recv_mul,hh]
  ext d ⟨z,j⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  cases j <;> simp [blockDiagonal_apply,slice,hM]

/-- No quotient chart, basis, receiving surjectivity or arbitrary chart
minor remains as an extra input. Every other owner block is inserted in
the given slots, without moving the chosen selected evaluations. -/
theorem raw_realize_local
    (es : Option H ↪ Option J) (eb : ∀ j,OwnerAt U B O₀ j ⊕ D j ≃ Axis (Option H) L)
    (F : Matrix (D none) (Option H ⊕ L) K)
    (x : ∀ j, U j ⊕ B j → Charts A P T B j → K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (w : J → H → K) (hw : FullEval w) (e : H ↪ J)
    (hx : ∀ j, Function.Surjective (of (x j)).mulVec)
    (hn : NoList (pullFrame F aa tt) x aa tt w) :
    ∃ p : ChartInputs (Option H) L (Option J) K D,
      ∃ M : Matrix (Coord H J L) (Coord H J L) K,
       (rawChart es eb p).basis * M = 1 ∧
       Function.Surjective (localRows (actualMatrix (rawChart es eb p) M) none).mulVec := by
  classical
  have hd : Fintype.card (D none) ≤ Fintype.card (Option H ⊕ L) := by
    rw [← Fintype.card_congr (eb none),Fintype.card_sum]
    omega
  obtain ⟨G,hG,hN⟩ := noList_onto_upgrade F x aa tt w hn hd
  obtain ⟨Y,hY,hsel⟩ := marked_slots es w hw e
  obtain ⟨B₀,M₀,h₀,hrow⟩ := receiving_slots (eb none) G hG
  choose Bs Ms hBM howner using fun j =>
    owner_slots (eb (some j)) (Equiv.sumCongr (aa j) (tt j)) (x j) (hx j)
  let C := fun j : Option J => j.elim B₀ Bs
  let N := fun j : Option J => j.elim M₀ Ms
  have hCN : blockDiagonal C * blockDiagonal N = 1 := by
    have he : (fun j => C j * N j) = 1 := by
      funext j
      cases j with
      | none => exact h₀
      | some j => exact hBM j
    rw [← blockDiagonal_mul,he,blockDiagonal_one]
  let p : ChartInputs (Option H) L (Option J) K D := (C,Y,fun _ => 1)
  refine ⟨p,blockDiagonal N,hCN,?_⟩
  exact raw_localRows_of_NoList es eb p _ hCN hY (fun _ => by simp [p]) G hG
    (recv_identity_chart eb N G hrow) x aa tt w hw e hsel hN howner

#print axioms raw_realize_local
end
end RectangularH3.Projective
