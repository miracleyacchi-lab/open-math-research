import PencilPairsLocal

namespace RectangularH3.ShortPencil.Wide

noncomputable section

abbrev Extra (m k : ℕ) := (Fin m × Bool) ⊕ Fin k
abbrev ColAxis (s d m k : ℕ) := Axis s d ⊕ Extra m k
abbrev More (s d m k : ℕ) :=
  Ext s d ⊕ ((Fin d × Extra m k) ⊕ (Fin s × Extra m k) ⊕ (Fin m ⊕ Fin k))

variable {s d m k : ℕ}

def turn : Extra m k → Bool
  | .inl (_,b) => b
  | .inr _ => false

def duo (s : ℕ) (b : Bool) (j : Fin s) :=
  if b then right s j else left s j

def missing (s : ℕ) (b : Bool) :=
  if b then first s else last s

theorem duo_cases (i : Head s) (b : Bool) :
    i=missing s b ∨ ∃ j : Fin s, i=duo s b j false ∨ i=duo s b j true := by
  cases b
  · exact left_cases i
  · exact right_cases i

theorem duo_ne (s : ℕ) (b : Bool) (j : Fin s) :
    duo s b j false ≠ duo s b j true := by
  cases b
  · exact (pair_ne s j).1
  · exact (pair_ne s j).2

def xx : More s d m k → Axis s d → ℂ
  | .inl i => xPattern i
  | .inr (.inl (i,_)) => e (.inr i)
  | .inr (.inr (.inl (l,j))) =>
      e (.inl (duo s (turn j) l false)) + e (.inl (duo s (turn j) l true))
  | .inr (.inr (.inr (.inl _))) => e (.inl (last s)) + e (.inl (first s))
  | .inr (.inr (.inr (.inr _))) => e (.inl (last s))

def yy : More s d m k → ColAxis s d m k → ℂ
  | .inl i => Sum.elim (yPattern i) (fun _ => 0)
  | .inr (.inl (_,j)) => e (.inr j)
  | .inr (.inr (.inl (_,j))) => e (.inr j)
  | .inr (.inr (.inr (.inl q))) =>
      e (.inr (.inl (q,false))) + e (.inr (.inl (q,true)))
  | .inr (.inr (.inr (.inr q))) => e (.inr (.inr q))

def place (F : Axis s d × Axis s d × Bool → ℂ) :
    Axis s d × ColAxis s d m k × Bool → ℂ :=
  fun p => Sum.elim (fun j => F (p.1,j,p.2.2)) (fun _ => 0) p.2.1

theorem base_cells (hs : 0<s)
    (S : Submodule ℂ (Axis s d × ColAxis s d m k × Bool → ℂ))
    (ownL : ∀ u (j : ColAxis s d m k), cell (.inl u) j (pencil u) ∈ S)
    (ownR : ∀ (i : Axis s d) v, cell i (.inl (.inl v)) (pencil v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl (.inl u)) w ∈ S)
    (outside : ∀ i w, ten (xx i) (yy i) w ∈ S) :
    ∀ (i j : Axis s d) w, cell i (.inl j) w ∈ S := by
  let T : Submodule ℂ (Axis s d × Axis s d × Bool → ℂ) :=
    { carrier := { F | place F ∈ S }
      zero_mem' := by
        have H : place (0 : Axis s d × Axis s d × Bool → ℂ) =
            (0 : Axis s d × ColAxis s d m k × Bool → ℂ) := by
          funext p; rcases p with ⟨u,v|v,w⟩ <;> rfl
        change place 0 ∈ S; rw [H]; exact S.zero_mem
      add_mem' := by
        intro f g hf hg
        change place (f + g) ∈ S
        have H : place (f+g) = place (m:=m) (k:=k) f + place g := by
          funext p; rcases p with ⟨u,v|v,w⟩ <;> simp [place]
        rw [H]
        exact S.add_mem hf hg
      smul_mem' := by
        intro t f hf
        change place (t • f) ∈ S
        have H : place (t • f) = t • place (m:=m) (k:=k) f := by
          funext p; rcases p with ⟨u,v|v,w⟩ <;> simp [place]
        rw [H]
        exact S.smul_mem t hf }
  have hc (i j : Axis s d) (w : Bool → ℂ) : cell i j w ∈ T ↔ cell i (.inl j) w ∈ S := by
    change place (cell i j w) ∈ S ↔ _
    have H : place (m:=m) (k:=k) (cell i j w) = cell i (.inl j) w := by
      funext p; rcases p with ⟨u,v|v,w⟩ <;> simp [place,cell,e,ten]
    rw [H]
  have ext (u : Ext s d) (w : Bool → ℂ) : ten (xPattern u) (yPattern u) w ∈ T := by
    change place (ten _ _ _) ∈ S
    convert outside (.inl u) w using 1
    funext p; rcases p with ⟨u,v|v,w⟩ <;> simp [place,ten,xx,yy]
  exact fun i j w => (hc i j w).mp <| all_cells hs T
    (fun u j => (hc _ _ _).mpr (ownL u _))
    (fun i v => (hc _ _ _).mpr (ownR i v))
    (fun u w => (hc _ _ _).mpr (ownD u w))
    ext i j w

#print axioms base_cells
end
end RectangularH3.ShortPencil.Wide
