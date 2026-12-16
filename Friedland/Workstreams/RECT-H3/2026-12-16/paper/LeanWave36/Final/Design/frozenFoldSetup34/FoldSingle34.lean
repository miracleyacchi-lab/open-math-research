import FoldChart34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ} {S : T n g h f} {i j : A n} {u v : Owner n g h}

def Fixed (S : T n g h f) (i : A n) (u : Owner n g h) :=
  ∀ w, cell (xA i) (y u) w ∈ S

theorem Active.single (H : Active S) (ij : i≠j) (uv : u≠v)
    (iu : α i≠u) (iv : α i≠v) (ju : α j≠u) (jv : α j≠v)
    (p : ∀ w, cell (xA i) (y u) w + cell (xA j) (y v) w ∈ S) :
    Fixed S i u ∧ Fixed S j v :=
  separate S (xA i) (xA j) (y u) (y v) (code_inj.ne iu) (code_inj.ne (neA ij))
    (code_inj.ne iv) (code_inj.ne ju.symm) (code_inj.ne uv) (code_inj.ne jv)
    (H.a i _) (H.right _ u) (H.a j _) (H.right _ v) p

theorem single_cross (ij : i≠j) (uv : u≠v)
    (iu : α i≠u) (iv : α i≠v) (ju : α j≠u) (jv : α j≠v) :
    Pack 1 (fun S : T n g h f => Active S → Fixed S i v → Fixed S j u →
      Fixed S i u ∧ Fixed S j v) := by
  refine Pack.one (two (xA i) (xA j)) (two (y u) (y v)) ?_
  intro S prod H A B
  apply H.single ij uv iu iv ju jv
  intro w
  apply (S.add_mem_iff_left (S.add_mem (A w) (B w))).mp
  convert prod w using 1
  funext z
  simp only [cell,ten,two,Pi.add_apply]
  ring

theorem single_sq (ij : i≠j) (uv : u≠v)
    (iu : α i≠u) (iv : α i≠v) (ju : α j≠u) (jv : α j≠v) :
    Pack 2 (fun S : T n g h f => Active S →
      (Fixed S i u ∧ Fixed S j v) ∧ (Fixed S i v ∧ Fixed S j u)) := by
  refine Pack.ofType Fintype.card_bool (sign (xA i) (xA j)) (sign (y u) (y v)) ?_
  intro S prod H
  constructor
  · apply H.single ij uv iu iv ju jv
    intro w
    convert S.smul_mem (2:ℂ)⁻¹ (S.add_mem (prod false w) (prod true w)) using 1
    funext z
    simp only [cell,ten,sign,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Bool.false_eq_true,if_false,if_true]
    ring
  · apply H.single ij uv.symm iv iu jv ju
    intro w
    convert S.smul_mem (2:ℂ)⁻¹ (S.sub_mem (prod false w) (prod true w)) using 1
    funext z
    simp only [cell,ten,sign,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Bool.false_eq_true,if_false,if_true]
    ring

theorem diag_alpha (H : Active S) (i : A n) : Fixed S i (α i) := by
  intro w
  simpa only [α,x,fold_a] using H.diag (α i) w

#print axioms single_cross
#print axioms single_sq
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
