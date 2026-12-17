import CenteredPlanGrid106

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a : ℕ} {K E : Fin a → ℕ}

def receivingProduct (g : Fin a) (u : Fin (K g) → ℂ) (v : Fin (E g) → ℂ) :
    Slots K E → ℂ := fun i =>
  if h : i.1 = g then u (h.rec i.2.1) * v (h.rec i.2.2) else 0

theorem receiving_product_linear {g : Fin a} {n : ℕ}
    (R : Submodule ℂ (Slots K E → ℂ))
    (Y : Matrix (Fin n) (Fin (K g)) ℂ) (v : Fin (E g) → ℂ)
    (hm : ∀ j, receivingProduct g (Y j) v ∈ R)
    (u : Fin n → ℂ) :
    receivingProduct g (vecMul u Y) v ∈ R := by
  convert R.sum_mem (t := Finset.univ) (fun j _ => R.smul_mem (u j) (hm j)) using 1
  funext i
  by_cases h : i.1=g
  · subst g
    simp only [receivingProduct,dif_pos rfl,dif_pos trivial,vecMul_apply_eq_sum,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  · simp [receivingProduct,h]

/-- The receiving rank test uses actual supported products. The third-axis
labels span one receiver; every such label has a jointly spanning list of
middle contributions in its original slot. The inverse transformations
are computed on these actual lists, not given as coefficient certificates. -/
theorem receiving_top_of_physical_slots
    (R : Submodule ℂ (Slots K E → ℂ))
    (Z : ∀ g, Matrix (Fin (E g)) (Fin (E g)) ℂ)
    (n : ∀ g, Fin (E g) → ℕ)
    (Y : ∀ g h, Matrix (Fin (n g h)) (Fin (K g)) ℂ)
    (hz : ∀ g, Function.Surjective (fun u => vecMul u (Z g)))
    (hy : ∀ g h, Function.Surjective (fun u => vecMul u (Y g h)))
    (hm : ∀ g h j, receivingProduct g (Y g h j) (Z g h) ∈ R) :
    R = ⊤ := by
  classical
  apply top_of_supported_receiver_maps R
  intro g
  apply top_unique
  intro v _
  choose u hu using (fun j : Fin (K g) => hz g (fun k => v (j,k)))
  let w : Slots K E → ℂ :=
    ∑ h : Fin (E g), receivingProduct g (fun j => u j h) (Z g h)
  have hw : w ∈ R := by
    apply R.sum_mem
    intro h _
    obtain ⟨b,hb⟩ := hy g h (fun j => u j h)
    rw [←hb]
    exact receiving_product_linear R (Y g h) (Z g h) (hm g h) b
  have hs : w ∈ blockSupported g := by
    intro i hi
    simp [w,receivingProduct,hi]
  refine Submodule.mem_map.mpr ⟨w,⟨hw,hs⟩,?_⟩
  funext p
  rcases p with ⟨j,k⟩
  change w ⟨g,(j,k)⟩=v (j,k)
  simpa only [w,Finset.sum_apply,receivingProduct,dif_pos rfl,dif_pos trivial,vecMul_apply_eq_sum] using
    congrFun (hu j) k

#print axioms receiving_top_of_physical_slots
end
end RectangularH3.Centered.AmbientCharge
