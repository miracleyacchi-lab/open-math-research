import ActualPaths
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks TriangularRightChart
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype S] {s : I → ℕ} {l : K → ℕ}

abbrev OneAt {A : Type} [DecidableEq A] (U : Finset A) (a : A) := {_j : Unit // a ∈ U}

def chosen {A : Type} [DecidableEq A] (U : Finset A) (a : A) : OneAt U a ↪ Fin 5 :=
  ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩

theorem one_count {A : Type} [Fintype A] [DecidableEq A] (U : Finset A) :
    (∑ a,Fintype.card (OneAt U a))=U.card := by
  have h (a : A) : Fintype.card (OneAt U a) = if a ∈ U then 1 else 0 := by
    by_cases ha : a ∈ U
    · rw [if_pos ha]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨(),ha⟩,fun _ => Subsingleton.elim _ _⟩
    · rw [if_neg ha]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun j => ha j.2⟩
  simp [h]

def assign (U : Finset (Output l)) (C : Matrix (Input l) (Output l) ℂ)
    (θ : ℂ) (g : Input l) (a : Output l) (_ : OneAt U a) := θ*C g a

theorem end_assignment (U : Finset (Output l)) (C : Matrix (Input l) (Output l) ℂ)
    (hC : ∀ g a,a ∉ U → C g a = 0) (θ : ℂ) (g : Input l) (a : Output l) :
    endData (assign U C θ) g a = θ*C g a := by
  unfold endData
  by_cases ha : a ∈ U
  · let j : Sigma (OneAt U) := ⟨a,⟨(),ha⟩⟩
    rw [Finset.sum_eq_single j]
    · simp [j,assign]
    · rintro ⟨b,i⟩ _ hne
      have h : b ≠ a := by
        intro h
        subst b
        exact hne (congrArg (fun i : OneAt U a => Sigma.mk a i) (Subsingleton.elim _ _))
      exact if_neg h
    · simp
  · rw [hC g a ha,mul_zero]
    exact Finset.sum_eq_zero fun j _ => if_neg (show j.1 ≠ a from fun e => ha (by rw [← e]; exact j.2.2))

def endpointCorrection (C : Matrix (Input l) (Output l) ℂ) (v : I → Positions s) (t : ℕ) :
    Matrix (Input l × Output s) (Output l × Input s) ℂ :=
  fun q p => C q.1 p.1*(matShift v ^ (t+2)*selector (low s)) q.2 p.2

theorem actual_endpoints (U : Finset (Output l)) (C : Matrix (Input l) (Output l) ℂ)
    (hC : ∀ g a,a ∉ U → C g a = 0) (θ : ℂ) (v : I → Positions s) (t : ℕ)
    (r : S ↪ Nodes (Output s) (Input s))
    (slots : Fintype.card (Output l) + U.card ≤ Fintype.card (Input l)*2)
    (cap : U.card + Fintype.card S ≤ Fintype.card (Output l)*5 + Fintype.card (Input l)*2) :
    ∃ (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ) (z : Input s → ℂ)
      (V : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma (OneAt U) → ℂ),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ V*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=Input l) (fun a => chosen U a) r (nodes x z) u ∧
      (pathBase l s + θ • endpointCorrection C v t).rank ≤
        (selectedSum (leftArrays (leftData (assign U C θ))) beta x z V u).rank := by
  rw [← one_count U] at slots cap
  have h := path_realization (chosen U) r slots cap (assign U C θ) v t
  have eq : pathExtra (assign U C θ) v t=θ • endpointCorrection C v t := by
    ext q p
    simp only [pathExtra,end_assignment U C hC,Matrix.smul_apply,smul_eq_mul,endpointCorrection,mul_assoc]
  rw [eq] at h
  exact h
#print axioms actual_endpoints
end
end ResearchVerification.Friedland.RectH2.Chain
