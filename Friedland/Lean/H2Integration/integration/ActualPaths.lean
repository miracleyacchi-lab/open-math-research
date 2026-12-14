import MatrixShift
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks TriangularRightChart
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype S] {s : I → ℕ} {l : K → ℕ}

/-- Whole two-term matrix, including the zeros between distinct path pairs. -/
def pathBase (l : K → ℕ) (s : I → ℕ) :
    Matrix (Input l × Output s) (Output l × Input s) ℂ :=
  fun q p => selector (low l) p.1 q.1 * selector (low s) q.2 p.2 +
    selector (high l) p.1 q.1 * selector (high s) q.2 p.2

omit [Fintype I] [Fintype K] in
theorem block_entry (l : K → ℕ) (s : I → ℕ) (k : K) (i : I)
    (q : CanonicalMatrix.Out (l k) (s i)) (p : CanonicalMatrix.In (l k) (s i)) :
    pathBase l s (⟨k,q.1⟩,⟨i,q.2⟩) (⟨k,p.1⟩,⟨i,p.2⟩) =
      CanonicalMatrix.pair (l k) (s i) q p := by
  simp [pathBase,selector,low,high,CanonicalMatrix.pair,Fin.ext_iff]
  split_ifs <;> first | ring1 | (exfalso;omega)

variable {J : Output l → Type} [∀ a,Fintype (J a)]

def leftData (d : Input l → ∀ a,J a → ℂ) (g : Input l) (a : Output l) :
    Fin 2 ⊕ J a → ℂ :=
  Sum.elim (fun i => ![selector (low l) a g,selector (high l) a g] i) (d g a)

def endData (d : Input l → ∀ a,J a → ℂ) (g : Input l) (a : Output l) :=
  ∑ j : Sigma J, if j.1=a then d g j.1 j.2 else 0

def pathExtra (d : Input l → ∀ a,J a → ℂ) (v : I → Positions s) (t : ℕ) :
    Matrix (Input l × Output s) (Output l × Input s) ℂ :=
  fun q p => endData d q.1 p.1 * (matShift v ^ (t+2) * selector (low s)) q.2 p.2

theorem entry_terminal (d : Input l → ∀ a,J a → ℂ) (v : I → Positions s) (t : ℕ)
    (i : I) (hs : s i=t+1) (g : Input l) (a : Output l) (b : Output s) :
    pathExtra d v t (g,b) (a,⟨i,⟨0,by omega⟩⟩) = endData d g a*v i b.1 b.2 := by
  unfold pathExtra
  rw [matrix_terminal _ _ _ hs]

theorem three_term (d : Input l → ∀ a,J a → ℂ) (v : I → Positions s) (t : ℕ) :
    powerSum (mergeLeft (leftArrays (leftData d))) (matShift v) (selector (low s)) t =
      pathBase l s + pathExtra d v t := by
  ext q p
  rw [powerSum,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,Matrix.add_apply]
  change _ * ((matShift v ^ (0:ℕ) * selector (low s)) q.2 p.2) +
    (_ * ((matShift v ^ (1:ℕ) * selector (low s)) q.2 p.2) +
     _ * ((matShift v ^ (t+2) * selector (low s)) q.2 p.2)) = _
  rw [pow_zero,Matrix.one_mul,pow_one,shift_selector,← add_assoc]
  rfl

/-- Both charts use one node tuple. The input lower bound concerns the complete
perturbed pencil, not either of its first two terms separately. -/
theorem path_realization (idx : ∀ a,J a ↪ Fin 5)
    (r : S ↪ Nodes (Output s) (Input s))
    (slots : Fintype.card (Output l) + (∑ a,Fintype.card (J a)) ≤ Fintype.card (Input l)*2)
    (cap : (∑ a,Fintype.card (J a)) + Fintype.card S ≤
        Fintype.card (Output l)*5 + Fintype.card (Input l)*2)
    (d : Input l → ∀ a,J a → ℂ) (v : I → Positions s) (t : ℕ) :
    ∃ (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ) (z : Input s → ℂ)
      (V : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma J → ℂ),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ V*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=Input l) (fun a => idx a) r (nodes x z) u ∧
      (pathBase l s + pathExtra d v t).rank ≤
        (selectedSum (leftArrays (leftData d)) beta x z V u).rank := by
  have h := paired_repair idx r slots cap (leftData d) (matShift v) (selector (low s)) t
  rw [three_term] at h
  exact h
#print axioms block_entry
#print axioms entry_terminal
#print axioms path_realization
end
end ResearchVerification.Friedland.RectH2.Chain
