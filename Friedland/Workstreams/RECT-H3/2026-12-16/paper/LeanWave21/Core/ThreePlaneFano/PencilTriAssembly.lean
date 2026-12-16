import PencilTriFano
import PencilTriStrip

namespace RectangularH3.ShortPencil.Tri

noncomputable section

abbrev Out (d : ℕ) := Fin d × Fin 3
abbrev Axis3 (d : ℕ) := Fin 7 ⊕ Out d
abbrev Strip (d : ℕ) := (Out d × Fin 2 × Bool) ⊕ (Fin d × Bool)
abbrev Ext3 (d e : ℕ) := (Out d × Out e) ⊕ (Fin 7 × Bool) ⊕ (Strip e ⊕ Strip d)

def nearX {d e : ℕ} : Strip e → Axis3 d → ℂ
  | .inl (j,q,b) => two (.inl (cut j.2 q (lo b))) (.inl (cut j.2 q (hi b)))
  | .inr (_,b) => two (.inl (skip (lo b))) (.inl (skip (hi b)))

def nearY {f : ℕ} : Strip f → Axis3 f → ℂ
  | .inl (j,_,_) => e (.inr j)
  | .inr (k,b) => two (.inr (k,lo b)) (.inr (k,hi b))

def productX {d f : ℕ} : Ext3 d f → Axis3 d → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl (ℓ,b)) => lineX Sum.inl ℓ b
  | .inr (.inr (.inl j)) => nearX j
  | .inr (.inr (.inr i)) => nearY i

def productY {d f : ℕ} : Ext3 d f → Axis3 f → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl (ℓ,_)) => lineY Sum.inl ℓ
  | .inr (.inr (.inl j)) => nearY j
  | .inr (.inr (.inr i)) => nearX i

def flip {I J K : Type*} : (J × I × K → ℂ) →ₗ[ℂ] (I × J × K → ℂ) where
  toFun f p := f (p.2.1,p.1,p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem flip_ten {I J K : Type*} (x : I → ℂ) (y : J → ℂ) (z : K → ℂ) :
    flip (ten x y z) = ten y x z := by
  funext p
  change x p.2.1 * y p.1 * z p.2.2 = y p.1 * x p.2.1 * z p.2.2
  rw [mul_comm (x p.2.1)]

theorem all_cells {d f : ℕ} (S : Submodule ℂ (Axis3 d × Axis3 f × Fin 3 → ℂ))
    (ownL : ∀ u j, cell (.inl u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (.inl v) (moment v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (productX i) (productY i) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  have hh := full_head S Sum.inl Sum.inl ownL ownR ownD
    (fun ℓ b w => outside (.inr (.inl (ℓ,b))) w)
  have right := full_strip S Sum.inl (fun j => .inr j) (fun _ _ => ownL _ _)
    (fun j q b w => outside (.inr (.inr (.inl (.inl (j,q,b))))) w)
    (fun j b w => outside (.inr (.inr (.inl (.inr (j,b))))) w)
  have left : ∀ j i w, cell (.inr i) (.inl j) w ∈ S := by
    let T := S.comap flip
    have L := full_strip T (Sum.inl : Fin 7 → Axis3 f) (fun i : Out d => (Sum.inr i : Axis3 d))
    have H : ∀ (j : Fin 7) (i : Out d) (w : Fin 3 → ℂ),
        cell (Sum.inl j) (Sum.inr i) w ∈ T := by
      apply L
      · intro j i; simpa [T,cell] using ownR (.inr i) j
      · intro j q b w
        simpa [T,productX,productY,nearX,nearY] using outside (.inr (.inr (.inr (.inl (j,q,b))))) w
      · intro j b w
        simpa [T,productX,productY,nearX,nearY] using outside (.inr (.inr (.inr (.inr (j,b))))) w
    intro j i w
    simpa only [T,Submodule.mem_comap,cell,flip_ten] using H j i w
  rintro (i|i) (j|j) w
  · exact hh _ _ w
  · exact right _ _ w
  · exact left _ _ w
  · exact outside (.inl (i,j)) w

#print axioms all_cells
end
end RectangularH3.ShortPencil.Tri
