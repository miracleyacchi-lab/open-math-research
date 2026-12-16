import ProjectiveVisits

/-! PROJECTIVE_RECORD §§2–4.  Join all input columns for one output.
The zero-list conclusion is a linear theorem, not a rank heuristic.
A_j,P_j and T_j,B_j are the retained and omitted positions. Their global
labels are identified by honest equivalences, different for each column.
The omitted scalar at none is recovered by the trace, not counted twice. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
variable {K H J D L : Type*} [Field K] [Fintype H] [Fintype D] [DecidableEq D]
  {A P T B U : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (P j)]
  [∀ j, Fintype (T j)] [∀ j, Fintype (B j)] [∀ j, Fintype (U j)]

abbrev Charts (A P T B : J → Type*) (j : J) := Expanded (A j) (P j) (T j) (B j)

omit [DecidableEq D] in
def NoList (F : ∀ j, Matrix D (Charts A P T B j) K)
    (x : ∀ j, U j ⊕ B j → Charts A P T B j → K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (w : J → H → K) : Prop :=
  ∀ (v : ∀ j, U j ⊕ B j → D → K) (s : H → H → K) (y : L → D → H → K),
    (∀ j u, ∑ d, v j u d * (F j *ᵥ x j u) d = 0) →
    (∀ j a h, aa j a = some h →
      phi (F j) (x j) (v j) (.inr a) = ∑ i, w j i * s h i) →
    (∀ j t d, phi (F j) (x j) (v j) (.inl (t,d)) = ∑ i, w j i * y (tt j t) d i) →
    v = 0 ∧ s = 0 ∧ y = 0

theorem no_list (F : ∀ j, Matrix D (Charts A P T B j) K)
    (x : ∀ j, U j ⊕ B j → Charts A P T B j → K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (w : J → H → K) (hw : FullEval w)
    (ea : H → H ↪ J) (et : L → D × H ↪ J)
    (ha : ∀ h i, ∃ p : P (ea h i), aa (ea h i) (.inr p) = some h)
    (ht : ∀ l d i, ∃ b : B (et l (d,i)), tt (et l (d,i)) (.inr b) = l)
    (tests : ∀ j, Tests (F j) (x j) (fun b => batch et j (tt j (.inr b)))) :
    NoList F x aa tt w := by
  intro v s y hp hs hy
  have h_s : s = 0 := by
    funext h
    apply hw (ea h)
    intro i
    obtain ⟨p,he⟩ := ha h i
    rw [← hs (ea h i) (.inr p) h he]
    exact (tests (ea h i)).scalar _ p
  have h_y : y = 0 := by
    suffices hz : ∀ l d, y l d = 0 from funext fun l => funext fun d => hz l d
    apply batch_test et w hw y
    intro l d i
    obtain ⟨b,hb⟩ := ht l d i
    have he := (tests (et l (d,i))).tail _ (hp (et l (d,i))) b
    simp_rw [hy,hb] at he
    exact he
  refine ⟨?_,h_s,h_y⟩
  funext j
  apply (tests j).injective _ (hp j)
  apply erase_anchor _ _ _ (hp j) ((aa j).symm none)
  · intro a hne
    cases he : aa j a with
    | none =>
      exact (hne ((aa j).eq_symm_apply.mpr he)).elim
    | some h =>
      rw [hs j a h he,h_s]
      simp
  · intro t d
    rw [hy,h_y]
    simp

#print axioms no_list
end
end RectangularH3.Projective
