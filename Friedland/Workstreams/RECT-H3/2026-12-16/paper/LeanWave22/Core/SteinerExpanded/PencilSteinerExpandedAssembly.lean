import PencilSteinerExpandedStrip

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

abbrev ExpandedAxis (s d k : ℕ) := Fin (3*s+1) ⊕ Outside d k
abbrev ExpandedStrip (s d k : ℕ) :=
  (Outside d k × Fin s × Bool) ⊕ ((Fin d × Bool) ⊕ Fin k)
abbrev ExpandedExt (s m d f i j : ℕ) :=
  (Outside d i × Outside f j) ⊕ (Fin m × Bool) ⊕
  (ExpandedStrip s f j ⊕ ExpandedStrip s d i)

def expandedX {s d f i j : ℕ} : ExpandedStrip s f j → ExpandedAxis s d i → ℂ
  | .inl (j,q,b) => two (.inl (cut s (turn j) q (lo b))) (.inl (cut s (turn j) q (hi b)))
  | .inr (.inl (_,b)) => two (.inl (skip s (lo b))) (.inl (skip s (hi b)))
  | .inr (.inr _) => e (.inl (skip s 0))

def expandedY {s f j : ℕ} : ExpandedStrip s f j → ExpandedAxis s f j → ℂ
  | .inl (j,_,_) => e (.inr j)
  | .inr (.inl (k,b)) => two (.inr (.inl (k,lo b))) (.inr (.inl (k,hi b)))
  | .inr (.inr k) => e (.inr (.inr k))

def expandedProductX {s m d f i j : ℕ} (D : Design (3*s+1) m) :
    ExpandedExt s m d f i j → ExpandedAxis s d i → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl (ℓ,b)) => lineX D Sum.inl ℓ b
  | .inr (.inr (.inl j)) => expandedX j
  | .inr (.inr (.inr i)) => expandedY i

def expandedProductY {s m d f i j : ℕ} (D : Design (3*s+1) m) :
    ExpandedExt s m d f i j → ExpandedAxis s f j → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl (ℓ,_)) => lineY D Sum.inl ℓ
  | .inr (.inr (.inl j)) => expandedY j
  | .inr (.inr (.inr i)) => expandedX i

theorem expanded_cells {s m d f p q : ℕ} (hs : 0<s) (D : Design (3*s+1) m) (S : Submodule ℂ (ExpandedAxis s d p × ExpandedAxis s f q × Fin 3 → ℂ))
    (ownL : ∀ u j, cell (.inl u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (.inl v) (moment v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (expandedProductX D i) (expandedProductY D i) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  have hh := full_head D S Sum.inl Sum.inl ownL ownR ownD
    (fun ℓ b w => outside (.inr (.inl (ℓ,b))) w)
  have right := expanded_strip hs S Sum.inl (fun j => .inr j) (fun _ _ => ownL _ _)
    (fun j q b w => outside (.inr (.inr (.inl (.inl (j,q,b))))) w)
    (fun j b w => outside (.inr (.inr (.inl (.inr (.inl (j,b)))))) w)
    (fun j w => outside (.inr (.inr (.inl (.inr (.inr j))))) w)
  have left : ∀ j i w, cell (.inr i) (.inl j) w ∈ S := by
    let T := S.comap Tri.flip
    have L := expanded_strip hs T (Sum.inl : Fin (3*s+1) → ExpandedAxis s f q) (fun i : Outside d p => (Sum.inr i : ExpandedAxis s d p))
    have H : ∀ (j : Fin (3*s+1)) (i : Outside d p) (w : Fin 3 → ℂ),
        cell (Sum.inl j) (Sum.inr i) w ∈ T := by
      apply L
      · intro j i; simpa [T,cell] using ownR (.inr i) j
      · intro j q b w
        simpa [T,expandedProductX,expandedProductY,expandedX,expandedY] using outside (.inr (.inr (.inr (.inl (j,q,b))))) w
      · intro j b w
        simpa [T,expandedProductX,expandedProductY,expandedX,expandedY] using outside (.inr (.inr (.inr (.inr (.inl (j,b)))))) w
      · intro j w
        simpa [T,cell,expandedProductX,expandedProductY,expandedX,expandedY] using
          outside (.inr (.inr (.inr (.inr (.inr j))))) w
    intro j i w
    simpa only [T,Submodule.mem_comap,cell,Tri.flip_ten] using H j i w
  rintro (i|i) (j|j) w
  · exact hh _ _ w
  · exact right _ _ w
  · exact left _ _ w
  · exact outside (.inl (i,j)) w

#print axioms expanded_cells
end
end RectangularH3.ShortPencil.Steiner
