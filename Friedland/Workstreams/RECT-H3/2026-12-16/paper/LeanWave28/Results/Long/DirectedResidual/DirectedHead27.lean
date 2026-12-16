import DirectedGraph27
import PencilSteinerExpandedAssembly

namespace RectangularH3.ShortPencil.Steiner.Directed
noncomputable section
/-- Unlike an unoriented Steiner design, a face pays for three directed
off-diagonal entries with a *single* genuine exterior label. -/
structure Bundle (t m : ℕ) where
  face : Fin m × Bool → Face (Fin t)
  proper : ∀ i, Good (face i)
  cover : ∀ u v, u≠v → ∃ i, Arc (face i) u v
  budget : 3*(2*m)=t*(t-1)

def evenBundle (n : ℕ) : Bundle (size n) (slots n) := by
  let A : Point n ≃ Fin (size n) := Fintype.equivFinOfCardEq (card_points n)
  let B : (Fin (slots n) × Bool) ≃ Lines n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,card_lines,Nat.mul_comm])
  refine ⟨fun i => transport A (lines n (B i)),
    fun i => good_map A.injective (lines_good _),?_,budget n⟩
  intro u v h
  obtain ⟨l,hl⟩ := lines_cover _ _ (A.symm.injective.ne h)
  refine ⟨B.symm l,?_⟩
  simpa only [Equiv.apply_symm_apply] using arc_map A hl

variable {t m : ℕ}
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def xHead (D : Bundle t m) (α : Fin t → I) (l : Fin m × Bool) :=
  two (α (D.face l).1) (α (D.face l).2.1)
def yHead (D : Bundle t m) (β : Fin t → J) (l : Fin m × Bool) :=
  two (β (D.face l).2.1) (β (D.face l).2.2)

/-- Supply (i,j), (i,k), (j,k) from a rectangular 2 by 2 support.
The fourth entry (j,j) is known by the diagonal arm. -/
theorem full_head (D : Bundle t m) (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin t → I) (β : Fin t → J)
    (ownL : ∀ u j, cell (α u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (β v) (moment v) ∈ S)
    (ownD : ∀ u x, cell (α u) (β u) x ∈ S)
    (prod : ∀ ℓ w, ten (xHead D α ℓ) (yHead D β ℓ) w ∈ S) :
    ∀ u v w, cell (α u) (β v) w ∈ S := by
  intro u v w
  by_cases huv : u=v
  · subst v; exact ownD _ _
  obtain ⟨l,h⟩ := D.cover u v huv
  let i := (D.face l).1
  let j := (D.face l).2.1
  let k := (D.face l).2.2
  have hij : i≠j := (D.proper l).1
  have hik : i≠k := (D.proper l).2.1
  have hjk : j≠k := (D.proper l).2.2
  have H (z : Fin 3 → ℂ) :
      cell (α i) (β j) z + cell (α i) (β k) z + cell (α j) (β k) z ∈ S := by
    apply (S.add_mem_iff_left (ownD j z)).mp
    convert prod l z using 1
    funext p
    simp only [xHead,yHead,i,j,k,two,cell,ten,Pi.add_apply]
    ring
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply three_cell S _ _ hij hik hjk (ownL _ _) (ownR _ _) _ w
    exact (S.add_mem_iff_left (ownR _ k)).mp
      ((S.add_mem_iff_left (ownR _ k)).mp (H (moment k)))
  · apply three_cell S _ _ hik hij hjk.symm (ownL _ _) (ownR _ _) _ w
    exact (S.add_mem_iff_right (ownR _ j)).mp
      ((S.add_mem_iff_left (ownL j _)).mp (H (moment j)))
  · apply three_cell S _ _ hjk hij.symm hik.symm (ownL _ _) (ownR _ _) _ w
    exact (S.add_mem_iff_right (S.add_mem (ownL i _) (ownL i _))).mp (H (moment i))

#print axioms evenBundle
#print axioms full_head
end
end RectangularH3.ShortPencil.Steiner.Directed
