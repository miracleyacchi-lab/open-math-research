import FoldPair34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ} {S : T n g h f}
def Foreign (u : Owner n g h) := ∀ i b, β i b≠u

theorem away {u v : Owner n g h} (hu : Foreign u) (hv : Foreign v) (ne : u≠v)
    (i : B n) : Away i u v := ⟨ne,hu i,hv i⟩
theorem away_own {i j : B n} (ij : i≠j) :
    Away (g:=g) (h:=h) i (β j false) (β j true) :=
  ⟨neB (by simp),fun _ => neB (fun e => ij (congrArg Prod.fst e)),
    fun _ => neB (fun e => ij (congrArg Prod.fst e))⟩

theorem own_cell (H : Active S) (i : B n) (b) : Paid S i (β i b) := by
  intro w
  simpa only [β,x,fold_b] using H.diag (β i b) w

theorem own2 : Pack 1 (fun S : T 0 g h f => Active S → ∀ i j b, Paid S i (β j b)) := by
  have ne : (0:B 0)≠1 := by decide
  have H := exchange (g:=g) (h:=h) (f:=f) ne (away_own ne) (away_own ne.symm)
  apply H.map
  intro S p H i j b
  obtain ⟨⟨u,v⟩,⟨x,y⟩⟩ := p H (own_cell H _ _) (own_cell H _ _) (own_cell H _ _) (own_cell H _ _)
  by_cases he : i=j
  · rw [he];exact own_cell H _ _
  fin_cases i <;> fin_cases j <;> cases b <;> first | assumption | exact (he rfl).elim

theorem own3 : Pack 3 (fun S : T 1 g h f => Active S → ∀ i j b, Paid S i (β j b)) := by
  have P := communal (g:=g) (h:=h) (f:=f) (by decide : (1:B 1)≠2)
    (away_own (by decide : (1:B 1)≠0)) (away_own (by decide : (2:B 1)≠0))
  have Q := communal (g:=g) (h:=h) (f:=f) (by decide : (2:B 1)≠0)
    (away_own (by decide : (2:B 1)≠1)) (away_own (by decide : (0:B 1)≠1))
  have U := communal (g:=g) (h:=h) (f:=f) (by decide : (0:B 1)≠1)
    (away_own (by decide : (0:B 1)≠2)) (away_own (by decide : (1:B 1)≠2))
  apply ((P.zip Q).zip U).map
  rintro S ⟨⟨p,q⟩,u⟩ H i j b
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩⟩ := p H
  obtain ⟨⟨b₁,b₂⟩,⟨b₃,b₄⟩⟩ := q H
  obtain ⟨⟨c₁,c₂⟩,⟨c₃,c₄⟩⟩ := u H
  by_cases he : i=j
  · rw [he];exact own_cell H _ _
  fin_cases i <;> fin_cases j <;> cases b <;> first | assumption | exact (he rfl).elim

theorem quartet (u : Fin 4 ↪ Owner 1 g h) (F : ∀ i, Foreign (u i)) :
    Pack 3 (fun S : T 1 g h f => Active S → ∀ i j, Paid S i (u j)) := by
  have L := away (F 0) (F 1) (u.injective.ne (by decide))
  have R := away (F 2) (F 3) (u.injective.ne (by decide))
  have P := communal (f:=f) (by decide : (0:B 1)≠1) (L _) (L _)
  have Q := communal (f:=f) (by decide : (1:B 1)≠2) (R _) (R _)
  have U := exchange (f:=f) (by decide : (2:B 1)≠0) (L _) (R _)
  apply ((P.zip Q).zip U).map
  rintro S ⟨⟨p,q⟩,u'⟩ H i j
  obtain ⟨⟨a₀,a₁⟩,⟨b₀,b₁⟩⟩ := p H
  obtain ⟨⟨b₂,b₃⟩,⟨c₂,c₃⟩⟩ := q H
  obtain ⟨⟨c₀,c₁⟩,⟨a₂,a₃⟩⟩ := u' H c₂ c₃ a₀ a₁
  fin_cases i <;> fin_cases j <;> assumption

#print axioms own2
#print axioms own3
#print axioms quartet
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
