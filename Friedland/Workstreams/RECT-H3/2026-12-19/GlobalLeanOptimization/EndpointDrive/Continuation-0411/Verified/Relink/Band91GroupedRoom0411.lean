import GroupedBalance0411
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- Exact rank slack 31 forces every owner to leave at least two rows. -/
theorem band91_grouped_room0411 {n : ℕ} (M : Fin 13→ℕ) (d : Fin 13→Fin n)
    (A : Fin 13→Fin 13→ℕ) (h : GroupedBudget0411 13 91 134 M d A) :
    ∀ g, M g≤11 := by
  have hM := h.2.2.2.2.1
  have hpairR (g : Fin 13) : M g+M ((finRotate 13).symm g)≤134 := by
    have h1 := hM g
    have h2 := hM ((finRotate 13).symm g)
    omega
  have hsum := grouped_margin_identity0411 M d A h hpairR
  norm_num at hsum
  intro g
  have hg : groupedMargin0411 13 91 134 M d A g≤31 := by
    calc
      _ ≤ ∑ g : Fin 13, groupedMargin0411 13 91 134 M d A g :=
        Finset.single_le_sum (fun i _=>grouped_margin_nonneg0411 M d A h i) (Finset.mem_univ g)
      _ = _ := hsum
  let p := M ((finRotate 13).symm g)
  let W : ℤ := ∑ j : Fin n, (j.val*groupedQuota0411 d A j g : ℕ)
  have hM0 := hM g
  have hp : p≤13 := hM _
  have hw : 0≤W := by
    dsimp [W]
    exact Finset.sum_nonneg (fun j _=>mul_nonneg (Int.natCast_nonneg j.val) (Int.natCast_nonneg (groupedQuota0411 d A j g)))
  change W - ((((13-M g)*(91-(M g+p)) : ℕ):ℤ) -
    ((134-M g-p : ℕ):ℤ))≤31 at hg
  by_contra! hh
  have hcases : M g=12 ∨ M g=13 := by omega
  rcases hcases with he|he
  · have hA : (13-M g)*(91-(M g+p))=79-p := by rw [he]; simp; omega
    have hB : 134-M g-p=122-p := by omega
    rw [hA,hB,Nat.cast_sub (show p≤79 by omega),Nat.cast_sub (show p≤122 by omega)] at hg
    norm_num only [Nat.cast_ofNat] at hg
    omega
  · have hA : (13-M g)*(91-(M g+p))=0 := by rw [he]; simp
    have hB : 134-M g-p=121-p := by omega
    rw [hA,hB,Nat.cast_sub (show p≤121 by omega)] at hg
    norm_num only [Nat.cast_zero,Nat.cast_ofNat] at hg
    omega

#print axioms band91_grouped_room0411
end RectangularH3.Backwards107
