import ContactPair

/-! The same pair configuration controls *all* quotients by the radial
products. In particular the quotient may move with the parameters. -/

namespace RectangularH3.Contact

variable {A B R T K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq A] [DecidableEq B]

def radial (x : R → A → K) (y : R → B → K) (r : R) : A × B → K :=
  fun (i,j) => x r i * y r j

def arm (x : R → A → K) (y : R → B → K) (r : R) (u : A ⊕ B) : A × B → K :=
  fun (i,j) => match u with
    | .inl a => if i = a then y r j else 0
    | .inr b => if j = b then x r i else 0

noncomputable def imageArm (Q : (A × B → K) →ₗ[K] V)
    (x : R → A → K) (y : R → B → K) (r : R) : Submodule K V :=
  Submodule.span K (Set.range (fun u => Q (arm x y r u)))

variable [Fintype A] [Fintype B] [Fintype R] [Fintype T]

theorem quotient_span (s : T ↪ R) (x : R → A → K) (y : R → B → K)
    (h : Function.Surjective (pairMatrix s x y).mulVec)
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (hr : ∀ r, Q (radial x y r) = 0) :
    Finset.univ.sup (fun q => imageArm Q x y (s q)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨v,rfl⟩ := hQ z
  obtain ⟨w,rfl⟩ := h v
  have hs : (pairMatrix s x y).mulVec w =
      ∑ j, w j • (fun i => pairMatrix s x y i j) := by
    funext i
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [hs,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  rcases j with r|⟨q,u⟩
  · change Q (radial x y r) ∈ _
    rw [hr]
    exact Submodule.zero_mem _
  · apply (Finset.le_sup (f := fun q => imageArm Q x y (s q)) (Finset.mem_univ q))
    apply Submodule.subset_span
    exact ⟨u,by cases u <;> rfl⟩

theorem generic_quotient_span [Fintype (T ↪ R)] (d : T ↪ A) (e : T ↪ B)
    (hc : (Fintype.card A - Fintype.card T) * (Fintype.card B - Fintype.card T)
      ≤ Fintype.card R - Fintype.card T) :
    Generic (fun z : PairVar A B R → K =>
      let x := fun r i => z (r,.inl i)
      let y := fun r j => z (r,.inr j)
      ∀ (s : T ↪ R) (Q : (A × B → K) →ₗ[K] V), Function.Surjective Q →
        (∀ r, Q (radial x y r) = 0) →
        Finset.univ.sup (fun q => imageArm Q x y (s q)) = ⊤) := by
  apply (generic_all_pair_spans d e hc).mono
  intro z h x y s
  exact quotient_span s _ _ (h s)

#print axioms generic_quotient_span
end RectangularH3.Contact
