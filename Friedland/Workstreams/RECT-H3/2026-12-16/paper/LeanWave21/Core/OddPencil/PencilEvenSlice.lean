import PencilHeteroLocal

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {u r : ℕ}

abbrev EvenHeads (u : ℕ) := Fin u × Bool

def evenMark (f : EvenHeads u ↪ Head u) : EvenHeads u → Bool → ℂ :=
  fun k => pencil (f k)

theorem evenMark_nonempty (u : ℕ) : Nonempty (EvenHeads u ↪ Head u) :=
  Function.Embedding.nonempty_of_card_le (by simp [EvenHeads,Head,Nat.mul_comm])

/-- For an even number of owners, adjacent pairing is exact on both
exterior strips, so no corner transfers are required. -/
theorem even_slice (ha : 2*u≤Fintype.card I) (hb : 2*u≤Fintype.card J)
    (hspace : (Fintype.card I-2*u)*(Fintype.card J-2*u) +
      u*(Fintype.card J-2*u)+(Fintype.card I-2*u)*u ≤ r-2*u)
    (f : EvenHeads u ↪ Head u) (q : EvenHeads u ↪ Fin r) :
    ∃ p : Var I J r → ℂ,
      Function.Surjective ((matrix q (evenMark f)).map (eval p)).mulVec := by
  classical
  obtain ⟨α⟩ : Nonempty (EvenHeads u ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by simpa [EvenHeads,Nat.mul_comm] using ha)
  obtain ⟨β⟩ : Nonempty (EvenHeads u ↪ J) :=
    Function.Embedding.nonempty_of_card_le (by simpa [EvenHeads,Nat.mul_comm] using hb)
  let A := ((Set.range α)ᶜ : Set I)
  let B := ((Set.range β)ᶜ : Set J)
  let F := (A × B) ⊕ ((Fin u × B) ⊕ (A × Fin u))
  let x₁ : F → I → ℂ
    | .inl (i,_) => e i.val
    | .inr (.inl (k,_)) => e (α (k,false)) + e (α (k,true))
    | .inr (.inr (i,_)) => e i.val
  let y₁ : F → J → ℂ
    | .inl (_,j) => e j.val
    | .inr (.inl (_,j)) => e j.val
    | .inr (.inr (_,k)) => e (β (k,false)) + e (β (k,true))
  have H : Fintype.card F ≤ r-Fintype.card (EvenHeads u) := by
    simpa only [F,A,B,Fintype.card_prod,Fintype.card_sum,Fintype.card_compl_set,
      Fintype.card_range,Fintype.card_fin,Fintype.card_bool,EvenHeads,Nat.mul_comm u,
      Nat.add_assoc] using hspace
  apply slice q (evenMark f) α β x₁ y₁ H
  intro S armL armR diag ext
  have hh (i j : EvenHeads u) (w : Bool → ℂ) : cell (α i) (β j) w ∈ S := by
    by_cases hij : i=j
    · subst j; exact diag _ _
    exact cell_two S _ _ (fun h => hij (f.injective h)) (armL _ _) (armR _ _) w
  have pair_ne (k : Fin u) : f (k,false) ≠ f (k,true) :=
    fun h => Bool.false_ne_true (congrArg Prod.snd (f.injective h))
  have LR (k : Fin u) (j : B) (w : Bool → ℂ) :
      cell (α (k,false)) j.val w ∈ S ∧ cell (α (k,true)) j.val w ∈ S := by
    have both (h : Bool → ℂ) : cell (α (k,false)) j.val h + cell (α (k,true)) j.val h ∈ S := by
      convert ext (.inr (.inl (k,j))) h using 1
      funext p
      simp only [x₁,y₁,cell,ten,Pi.add_apply]
      ring
    exact ⟨cell_two S _ _ (pair_ne k) (armL _ _)
      ((S.add_mem_iff_left (armL (k,true) _)).mp (both (evenMark f (k,true)))) w,
      cell_two S _ _ (pair_ne k).symm (armL _ _)
      ((S.add_mem_iff_right (armL (k,false) _)).mp (both (evenMark f (k,false)))) w⟩
  have RL (i : A) (k : Fin u) (w : Bool → ℂ) :
      cell i.val (β (k,false)) w ∈ S ∧ cell i.val (β (k,true)) w ∈ S := by
    have both (h : Bool → ℂ) : cell i.val (β (k,false)) h + cell i.val (β (k,true)) h ∈ S := by
      convert ext (.inr (.inr (i,k))) h using 1
      funext p
      simp only [x₁,y₁,cell,ten,Pi.add_apply]
      ring
    exact ⟨cell_two S _ _ (pair_ne k) (armR _ _)
      ((S.add_mem_iff_left (armR _ (k,true))).mp (both (evenMark f (k,true)))) w,
      cell_two S _ _ (pair_ne k).symm (armR _ _)
      ((S.add_mem_iff_right (armR _ (k,false))).mp (both (evenMark f (k,false)))) w⟩
  intro i j w
  by_cases hi : i ∈ Set.range α
  · obtain ⟨⟨k,b⟩,rfl⟩ := hi
    by_cases hj : j ∈ Set.range β
    · obtain ⟨l,rfl⟩ := hj
      exact hh _ _ w
    · cases b
      · exact (LR k ⟨j,hj⟩ w).1
      · exact (LR k ⟨j,hj⟩ w).2
  · by_cases hj : j ∈ Set.range β
    · obtain ⟨⟨k,b⟩,rfl⟩ := hj
      cases b
      · exact (RL ⟨i,hi⟩ k w).1
      · exact (RL ⟨i,hi⟩ k w).2
    · exact ext (.inl (⟨i,hi⟩,⟨j,hj⟩)) w

#print axioms even_slice
end
end RectangularH3.ShortPencil.Hetero
