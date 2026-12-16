import PencilSteinerExpandedAssembly

/-! For a head of cardinality 3s, divide all owner indices into full triples.
For each exterior row or column, two honest exterior labels per triple
supply the two links of chain_all. No omitted head or residue surcharge. -/
namespace RectangularH3.ShortPencil.Steiner.Bose
noncomputable section

abbrev Axis (s d : ℕ) := Fin (3*s) ⊕ Fin d
abbrev Strip (s d : ℕ) := Fin d × Fin s × Bool
abbrev Ext (s m d f : ℕ) :=
  (Fin d × Fin f) ⊕ (Fin m × Bool) ⊕ (Strip s f ⊕ Strip s d)

def pos {s : ℕ} (q : Fin s) (i : Fin 3) : Fin (3*s) := ⟨3*q.val + i.val,by omega⟩

theorem pos_inj {s : ℕ} (q : Fin s) : Function.Injective (pos q) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [pos] at he
  exact Fin.ext (by omega)

theorem pos_cover {s : ℕ} (i : Fin (3*s)) : ∃ q j, i=pos q j := by
  refine ⟨⟨i.val/3,by omega⟩,⟨i.val%3,by omega⟩,Fin.ext ?_⟩
  simp only [pos]
  omega

variable {s m d f : ℕ}

def extX (D : Design (3*s) m) : Ext s m d f → Axis s d → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl (l,b)) => lineX D Sum.inl l b
  | .inr (.inr (.inl (_,q,b))) => two (.inl (pos q (lo b))) (.inl (pos q (hi b)))
  | .inr (.inr (.inr (i,_,_))) => e (.inr i)

def extY (D : Design (3*s) m) : Ext s m d f → Axis s f → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl (l,_)) => lineY D Sum.inl l
  | .inr (.inr (.inl (j,_,_))) => e (.inr j)
  | .inr (.inr (.inr (_,q,b))) => two (.inl (pos q (lo b))) (.inl (pos q (hi b)))

theorem full_cells (D : Design (3*s) m) (S : Submodule ℂ (Axis s d × Axis s f × Fin 3 → ℂ))
    (ownL : ∀ u j, cell (.inl u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (.inl v) (moment v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (extX D i) (extY D i) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  rintro (i|i) (j|j) w
  · exact full_head D S Sum.inl Sum.inl ownL ownR ownD
      (fun l b w => outside (.inr (.inl (l,b))) w) i j w
  · obtain ⟨q,p,rfl⟩ := pos_cover i
    apply chain_all S (fun k => .inl (pos q k)) (fun _ => .inr j) (pos q)
      (pos_inj q) (fun _ => ownL _ _) _ p
    intro b z
    convert outside (.inr (.inr (.inl (j,q,b)))) z using 1
    funext y
    simp only [extX,extY,two,cell,ten,Pi.add_apply]
    ring
  · obtain ⟨q,p,rfl⟩ := pos_cover j
    apply chain_all S (fun _ => .inr i) (fun k => .inl (pos q k)) (pos q)
      (pos_inj q) (fun _ => ownR _ _) _ p
    intro b z
    convert outside (.inr (.inr (.inr (i,q,b)))) z using 1
    funext y
    simp only [extX,extY,two,cell,ten,Pi.add_apply]
    ring
  · exact outside (.inl (i,j)) w

#print axioms full_cells
end
end RectangularH3.ShortPencil.Steiner.Bose
