import EchoForestTolls39

/-! Each tested boundary character sees a nonzero response on the
same inverse column; testing one unrelated basis vector is not enough. -/
namespace RectangularH3.Wide29.Forest39.Raster.Sheet
noncomputable section
variable {j t k q n p : ℕ} [NeZero q] [NeZero t] [NeZero k] [NeZero j] [NeZero n]
    [Fact p.Prime]
    {B : Sheet j t k q n} {V : ℕ → ℕ → ℕ}

theorem observed (a : B.basic) (ok : B.answer p V)
    (y : Fin n → ℂ) (pr : Probe B.frame B.address 0 0 y) :
    ∃ v, LiftRow v y ∧ applyRow v (fun w => rhs (p:=p) V w (aux n))≠0 := by
  cases pr with
  | axis r z ne =>
    have nz : r.val≠0 ∨ z=true := by
      by_cases h : r.val=0
      · have hr : r=0 := Fin.ext h
        subst r
        cases z
        · exact (ne rfl).elim
        exact Or.inr rfl
      exact Or.inl h
    refine ⟨_,⟨polarity z,?_⟩,read_seen (bits (read ok.1 r) z nz)⟩
    intro i
    rw [liftRow,Int.cast_natCast]
    exact star_eq a r z 0 i
  | rim h ne =>
    have nh : h.val≠0 := fun e => ne (Fin.ext e)
    refine ⟨_,⟨polarity false,?_⟩,read_seen (read ok.2.1 h nh)⟩
    intro i
    rw [liftRow,Int.cast_natCast]
    exact star_eq a 0 false h i
  | extra e =>
    refine ⟨_,⟨1,?_⟩,read_seen (read ok.2.2 e)⟩
    intro i
    rw [liftRow,Int.cast_natCast,one_mul]
    exact corner_eq B e i

#print axioms observed
end
end RectangularH3.Wide29.Forest39.Raster.Sheet
