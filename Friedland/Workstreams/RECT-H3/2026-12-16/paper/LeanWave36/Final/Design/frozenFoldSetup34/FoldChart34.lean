import FoldProjection34
import DoubleAssemble31

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
abbrev A (n : ℕ) := Fin (2*n+3)
abbrev B (n : ℕ) := Fin (n+2)
abbrev R (n g h : ℕ) := A n ⊕ B n ⊕ Block g h × Bool
abbrev T (n g h f : ℕ) := Space (R n g h) (Double.Col n g h f)

variable {n g h f : ℕ}

def labels (n : ℕ) : (A n ⊕ B n × Bool) ≃ Point n := Fintype.equivOfCardEq (by
  simp only [A,B,Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,size]
  omega)
def first (i : A n) : Point n := labels n (.inl i)
def second (j : B n) (b : Bool) : Point n := labels n (.inr (j,b))
def α (i : A n) : Owner n g h := .inl (first i)
def β (j : B n) (b : Bool) : Owner n g h := .inl (second j b)
def xA (i : A n) : R n g h := .inl i
def xB (j : B n) : R n g h := .inr (.inl j)
def xK (p : Block g h) (b : Bool) : R n g h := .inr (.inr (p,b))

def fold : Double.Row n g h 0 → R n g h
  | .inl i => Sum.elim xA (fun k => xB k.1) ((labels n).symm i)
  | .inr (.inl (p,b)) => xK p b
  | .inr (.inr i) => Fin.elim0 i

theorem fold_a (i : A n) : fold (g:=g) (h:=h) (.inl (first i))=xA i := by
  simp only [fold,first,Equiv.symm_apply_apply,Sum.elim_inl]
theorem fold_b (i : B n) (b : Bool) :
    fold (g:=g) (h:=h) (.inl (second i b))=xB i := by
  simp only [fold,second,Equiv.symm_apply_apply,Sum.elim_inr]

theorem neA {i j : A n} (e : i≠j) : α (g:=g) (h:=h) i≠α j :=
  fun u => e <| Sum.inl.inj <| (labels n).injective <| Sum.inl.inj u
theorem neB {i j : B n} {b c : Bool} (e : (i,b)≠(j,c)) : β (g:=g) (h:=h) i b≠β j c :=
  fun u => e <| Sum.inr.inj <| (labels n).injective <| Sum.inl.inj u
theorem neAB (i : A n) (j : B n) (b : Bool) : α (g:=g) (h:=h) i≠β j b := by
  intro u
  cases (labels n).injective (Sum.inl.inj u)

def Active (S : T n g h f) := Owned (d:=0) (S.comap (proj fold))
variable {S : T n g h f}
theorem Active.left (H : Active S) (u : Owner n g h) (j : Double.Col n g h f) :
    cell (fold (x (d:=0) u)) j (dir u) ∈ S := by
  unfold Active at H
  simpa only [Submodule.mem_comap,proj_cell] using H.left u j

theorem Active.right (H : Active S) (i : R n g h) (u : Owner n g h) :
    cell i (y u) (dir u) ∈ S := by
  have hf : Function.Surjective (fold (n:=n) (g:=g) (h:=h)) := by
    rintro (j|j|⟨p,b⟩)
    · exact ⟨.inl (first j),fold_a j⟩
    · exact ⟨.inl (second j false),fold_b j false⟩
    · exact ⟨row p b,rfl⟩
  obtain ⟨j,rfl⟩ := hf i
  unfold Active at H
  simpa only [Submodule.mem_comap,proj_cell] using H.right j u

theorem Active.diag (H : Active S) (u : Owner n g h) (w) :
    cell (fold (x (d:=0) u)) (y u) w ∈ S := by
  unfold Active at H
  simpa only [Submodule.mem_comap,proj_cell] using H.diag u w

theorem Active.a (H : Active S) (i : A n) (j : Double.Col n g h f) :
    cell (xA i) j (dir (α (g:=g) (h:=h) i)) ∈ S := by
  simpa only [α,x,fold_a] using H.left (α i) j
theorem Active.b (H : Active S) (i : B n) (b : Bool) (j : Double.Col n g h f) :
    cell (xB i) j (dir (β (g:=g) (h:=h) i b)) ∈ S := by
  simpa only [β,x,fold_b] using H.left (β i b) j

#print axioms fold_a
#print axioms fold_b
#print axioms Active.left
#print axioms Active.right
#print axioms Active.diag
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
