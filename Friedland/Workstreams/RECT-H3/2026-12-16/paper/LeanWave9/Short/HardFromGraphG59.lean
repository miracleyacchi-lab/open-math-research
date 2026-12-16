import GraphMarksG59
import ShortEven
namespace RectangularH3.G59
noncomputable section
variable {a b c r : ℕ}

theorem hard_width_from_graph (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (h : ∀ t, e t false ≠ e t true) (ha : 4≤a)
    (high : Fin a → Bool) (k : ℕ)
    (hd : ∀ i, Fintype.card (Inc r e i) = if high i then k+1 else k)
    (hb : b≤c) (hk : k+1≤b) (hk' : b≤2*k) (he : b+c=2*k+(a-1))
    (pair : ∀ l, high l=false → GraphPair e R high l)
    (hcore : ComplexSpan a b c r) :
    ComplexSpan a (b+2) (c+2) (r+a) := by
  classical
  obtain ⟨p,hy,hz,hs⟩ := old_setup_of_degrees e R h high k hd hb hk hk' pair
  let anchor := finRotate a
  have hanchor (i : Fin a) : anchor i ≠ i := ShortJoint.rotate_no_fix (by omega) i
  have H (i : Fin a) :
      (b-Fintype.card (Inc r e i))+(c-Fintype.card (Inc r e i)) =
        if high i then a-3 else a-1 := by
    cases hh : high i <;> simp [hd,hh] <;> omega
  exact hard_graph_lift e R p h ha anchor hanchor hy hz high H
    (fun l hl => Classical.choice (hs l hl)) hcore
#print axioms hard_width_from_graph
end
end RectangularH3.G59
