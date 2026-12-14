import PairLabels
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
variable {A G B L S : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G] [Fintype S]
    [DecidableEq B] [DecidableEq L] [DecidableEq G] [DecidableEq A]
variable {J : A → Type} [∀ a,Fintype (J a)]

/-- Left data on a common node tuple. A donor at a selected high
node is used in just its own column, independently of other donors. -/
def leftArrays (p : G → ∀ a, Fin 2 ⊕ J a → ℂ) :
    Fin 2 ⊕ Sigma J → G → A → ℂ :=
  Sum.elim (fun i g a => p g a (.inl i))
    (fun q g a => if q.1=a then p g q.1 (.inr q.2) else 0)

theorem paired_repair (idx : ∀ a,J a ↪ Fin 5) (r : S ↪ Nodes B L)
    (slots : Fintype.card A + (∑ a,Fintype.card (J a)) ≤ Fintype.card G*2)
    (cap : (∑ a,Fintype.card (J a)) + Fintype.card S ≤
        Fintype.card A*5 + Fintype.card G*2)
    (p : G → ∀ a,Fin 2 ⊕ J a → ℂ) (H : Matrix B B ℂ) (E : Matrix B L ℂ) (t : ℕ) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ) (u : Fin 2 ⊕ Sigma J → ℂ),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ V*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=G) (fun a => idx a) r (nodes x z) u ∧
      (powerSum (mergeLeft (leftArrays p)) H E t).rank ≤
        (selectedSum (leftArrays p) beta x z V u).rank := by
  let lam : Fin 3 → ℂ := fun i => ((i.val+1 : ℕ) : ℂ)
  have hl : Function.Injective lam := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=ℂ) h))
  have h0 (i : Fin 3) : lam i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hz (i : Fin 3) : (4 : ℂ) ≠ lam i := by fin_cases i <;> norm_num [lam]
  obtain ⟨beta,x,z,V,u,hx,hx0,hV,hu,hu0,ha,_,hr⟩ :=
    split_labels (leftArrays p) H E t lam hl h0 4 (by norm_num) hz
  exact ⟨beta,x,z,V,u,hx,hx0,hV,hu,hu0,ha,
    TriangularLeftChart.fit_left idx r slots cap _ hx hx0 _ hu hu0 ha,hr⟩
#print axioms paired_repair
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart
