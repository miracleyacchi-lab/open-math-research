import ModTwoJoint29
import ModTwoLimb29
import ModTwoHead29

namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

abbrev GridAxis (n d : ℕ) := Fin (t n) ⊕ Fin d
abbrev Links (n : ℕ) := (Fin (n+1) × Bool) ⊕ Unit
abbrev External (K : Type) (n d f : ℕ) :=
    K ⊕ Added n ⊕ (Fin d × Fin f) ⊕ (Fin d × Links n) ⊕ (Fin f × Links n) ⊕ Group d f

variable {n d f : ℕ} {K : Type}

def stripVector (n : ℕ) (c : Fin 3) : Links n → GridAxis n d → ℂ
  | .inl (q,b) => two (.inl (run (node n) c q (lo b))) (.inl (run (node n) c q (hi b)))
  | .inr _ => two (.inl (node n (ax c))) (.inl (node n (byy c)))

def X (x : K → GridAxis n d → ℂ) : External K n d f → GridAxis n d → ℂ
  | .inl k => x k
  | .inr (.inl l) => addedX Sum.inl l
  | .inr (.inr (.inl (i,_))) => e (.inr i)
  | .inr (.inr (.inr (.inl (i,_)))) => e (.inr i)
  | .inr (.inr (.inr (.inr (.inl (j,l))))) => stripVector n (colColor d j) l
  | .inr (.inr (.inr (.inr (.inr g)))) => mixX (Sum.inl ∘ node n) Sum.inr g

def Y (y : K → GridAxis n f → ℂ) : External K n d f → GridAxis n f → ℂ
  | .inl k => y k
  | .inr (.inl l) => addedY Sum.inl l
  | .inr (.inr (.inl (_,j))) => e (.inr j)
  | .inr (.inr (.inr (.inl (i,l)))) => stripVector n (rowColor f i) l
  | .inr (.inr (.inr (.inr (.inl (j,_))))) => e (.inr j)
  | .inr (.inr (.inr (.inr (.inr g)))) => mixY (Sum.inl ∘ node n) Sum.inr g

/-- One simultaneous slice. All exterior products have already been
fixed, before the submodule or the requested vector is chosen. -/
theorem assemble (x : K → GridAxis n d → ℂ) (y : K → GridAxis n f → ℂ)
    (S : Submodule ℂ (GridAxis n d × GridAxis n f × Fin 3 → ℂ))
    (past : ∀ i j w, cell (.inl (old n i)) (.inl (old n j)) w ∈ S)
    (left : ∀ i j, cell (.inl i) j (moment i) ∈ S)
    (right : ∀ i j, cell i (.inl j) (moment j) ∈ S)
    (diag : ∀ i w, cell (.inl i) (.inl i) w ∈ S)
    (prod : ∀ (l : External K n d f) w, ten (X x l) (Y y l) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  have head := head_except_two S Sum.inl Sum.inl left right diag past
    (fun l => prod (.inr (.inl l)))
  have outer (i j w) : cell (.inr i) (.inr j) w ∈ S := prod (.inr (.inr (.inl (i,j)))) w
  have pairR (i : Fin d) (w) :
      cell (.inr i) (.inl (node n (ax (rowColor f i)))) w +
      cell (.inr i) (.inl (node n (byy (rowColor f i)))) w ∈ S := by
    convert prod (.inr (.inr (.inr (.inl (i,.inr ()))))) w using 1
    funext z
    simp only [cell,ten,X,Y,stripVector,two,Pi.add_apply]
    ring
  have pairC (j : Fin f) (w) :
      cell (.inl (node n (ax (colColor d j)))) (.inr j) w +
      cell (.inl (node n (byy (colColor d j)))) (.inr j) w ∈ S := by
    convert prod (.inr (.inr (.inr (.inr (.inl (j,.inr ())))))) w using 1
    funext z
    simp only [cell,ten,X,Y,stripVector,two,Pi.add_apply]
    ring
  have r (i : Fin d) := limb S (node n) (rowColor f i) (fun _ => .inr i) Sum.inl
    (fun _ => right _ _) (by
      intro q b w
      convert prod (.inr (.inr (.inr (.inl (i,.inl (q,b)))))) w using 1
      funext z
      simp only [cell,ten,X,Y,stripVector,two,Pi.add_apply]
      ring) (pairR i)
  have s (j : Fin f) := limb S (node n) (colColor d j) Sum.inl (fun _ => .inr j)
    (fun _ => left _ _) (by
      intro q b w
      convert prod (.inr (.inr (.inr (.inr (.inl (j,.inl (q,b))))))) w using 1
      funext z
      simp only [cell,ten,X,Y,stripVector,two,Pi.add_apply]
      ring) (pairC j)
  have h0 : node n 0≠node n 4 := (node n).injective.ne (by decide)
  have slots := joint_fill S (node n) (Sum.inl ∘ node n) (Sum.inl ∘ node n)
    (Sum.inr : Fin d → GridAxis n d) (Sum.inr : Fin f → GridAxis n f)
    (by
      rintro (b|i|j)
      · cases b <;> exact left _ _
      · exact (r i).2.2
      · exact left _ _)
    (by
      rintro (b|i|j)
      · cases b <;> exact right _ _
      · exact right _ _
      · exact (s j).2.1)
    (head _ _ (fun h => h0 h.1)) (head _ _ (fun h => h0 h.1))
    (fun i => (r i).1 _ ((node n).injective.ne (y_other _).1)
      ((node n).injective.ne (y_other _).2))
    (fun j => (s j).1 _ ((node n).injective.ne (x_other _).1)
      ((node n).injective.ne (x_other _).2))
    outer (fun g => prod (.inr (.inr (.inr (.inr (.inr g))))))
  rintro (i|i) (j|j) w
  · by_cases h : Unpaid i j
    · rcases h with ⟨rfl,rfl|rfl⟩
      · exact slots (.inl false) w
      · exact slots (.inl true) w
    · exact head i j h w
  · have H := slots (.inr (.inr j)) w
    by_cases h : i=node n (ax (colColor d j))
    · subst i; exact H
    by_cases k : i=node n (byy (colColor d j))
    · subst i; exact (S.add_mem_iff_right H).mp (pairC j w)
    exact (s j).1 i h k w
  · have H := slots (.inr (.inl i)) w
    by_cases h : j=node n (ax (rowColor f i))
    · subst j; exact (S.add_mem_iff_left H).mp (pairR i w)
    by_cases k : j=node n (byy (rowColor f i))
    · subst j; exact H
    exact (r i).1 j h k w
  · exact outer _ _ w

#print axioms assemble
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
