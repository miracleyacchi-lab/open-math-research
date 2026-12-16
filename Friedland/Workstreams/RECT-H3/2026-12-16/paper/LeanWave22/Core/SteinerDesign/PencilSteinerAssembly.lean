import PencilSteinerHead
import PencilSteinerStrip
import PencilTriAssembly

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

abbrev Out (d : ℕ) := Fin d × Fin 3
abbrev Axis3 (s d : ℕ) := Fin (3*s+1) ⊕ Out d
abbrev Strip (s d : ℕ) := (Out d × Fin s × Bool) ⊕ (Fin d × Bool)
abbrev Ext3 (s m d e : ℕ) := (Out d × Out e) ⊕ (Fin m × Bool) ⊕ (Strip s e ⊕ Strip s d)

def nearX {s d e : ℕ} : Strip s e → Axis3 s d → ℂ
  | .inl (j,q,b) => two (.inl (cut s j.2 q (lo b))) (.inl (cut s j.2 q (hi b)))
  | .inr (_,b) => two (.inl (skip s (lo b))) (.inl (skip s (hi b)))

def nearY {s f : ℕ} : Strip s f → Axis3 s f → ℂ
  | .inl (j,_,_) => e (.inr j)
  | .inr (k,b) => two (.inr (k,lo b)) (.inr (k,hi b))

def productX {s m d f : ℕ} (D : Design (3*s+1) m) : Ext3 s m d f → Axis3 s d → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl (ℓ,b)) => lineX D Sum.inl ℓ b
  | .inr (.inr (.inl j)) => nearX j
  | .inr (.inr (.inr i)) => nearY i

def productY {s m d f : ℕ} (D : Design (3*s+1) m) : Ext3 s m d f → Axis3 s f → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl (ℓ,_)) => lineY D Sum.inl ℓ
  | .inr (.inr (.inl j)) => nearY j
  | .inr (.inr (.inr i)) => nearX i

theorem all_cells {s m d f : ℕ} (hs : 0<s) (D : Design (3*s+1) m) (S : Submodule ℂ (Axis3 s d × Axis3 s f × Fin 3 → ℂ))
    (ownL : ∀ u j, cell (.inl u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (.inl v) (moment v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (productX D i) (productY D i) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  have hh := full_head D S Sum.inl Sum.inl ownL ownR ownD
    (fun ℓ b w => outside (.inr (.inl (ℓ,b))) w)
  have right := full_strip hs S Sum.inl (fun j => .inr j) (fun _ _ => ownL _ _)
    (fun j q b w => outside (.inr (.inr (.inl (.inl (j,q,b))))) w)
    (fun j b w => outside (.inr (.inr (.inl (.inr (j,b))))) w)
  have left : ∀ j i w, cell (.inr i) (.inl j) w ∈ S := by
    let T := S.comap Tri.flip
    have L := full_strip hs T (Sum.inl : Fin (3*s+1) → Axis3 s f) (fun i : Out d => (Sum.inr i : Axis3 s d))
    have H : ∀ (j : Fin (3*s+1)) (i : Out d) (w : Fin 3 → ℂ),
        cell (Sum.inl j) (Sum.inr i) w ∈ T := by
      apply L
      · intro j i; simpa [T,cell] using ownR (.inr i) j
      · intro j q b w
        simpa [T,productX,productY,nearX,nearY] using outside (.inr (.inr (.inr (.inl (j,q,b))))) w
      · intro j b w
        simpa [T,productX,productY,nearX,nearY] using outside (.inr (.inr (.inr (.inr (j,b))))) w
    intro j i w
    simpa only [T,Submodule.mem_comap,cell,Tri.flip_ten] using H j i w
  rintro (i|i) (j|j) w
  · exact hh _ _ w
  · exact right _ _ w
  · exact left _ _ w
  · exact outside (.inl (i,j)) w

#print axioms all_cells
end
end RectangularH3.ShortPencil.Steiner
