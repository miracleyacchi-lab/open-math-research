import Pack31

/-! A finite projection of the first factor along arbitrary fibres,
including non-injective maps. It sends genuine products to products.
In particular every old exterior label remains a single exterior label. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
variable {I J R : Type} [Fintype I] [DecidableEq R]

def push (π : I → R) (x : I → ℂ) (r : R) := ∑ i, e (π i) r * x i

def proj (π : I → R) : (I × J × Fin 4 → ℂ) →ₗ[ℂ] (R × J × Fin 4 → ℂ) where
  toFun z p := ∑ i, e (π i) p.1 * z (i,p.2)
  map_add' x y := by funext p; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext p
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem proj_ten (π : I → R) (x : I → ℂ) (y : J → ℂ) (w : Fin 4 → ℂ) :
    proj π (ten x y w) = ten (push π x) y w := by
  funext p
  change (∑ i, e (π i) p.1 * (x i * y p.2.1 * w p.2.2)) =
    (∑ i, e (π i) p.1 * x i) * y p.2.1 * w p.2.2
  simp only [Finset.sum_mul,mul_assoc]

theorem proj_cell [DecidableEq I] [DecidableEq J] (π : I → R)
    (i : I) (j : J) (w : Fin 4 → ℂ) : proj π (cell i j w) = cell (π i) j w := by
  have h : push π (e i) = e (π i) := by funext k;simp [push,e]
  rw [cell,proj_ten,h]
  rfl

theorem project (π : I → R) {n : ℕ} {P : Space I J → Prop} (A : Pack n P) :
    Pack n (fun S : Space R J => P (S.comap (proj π))) := by
  obtain ⟨u,v,h⟩ := A
  refine ⟨push π ∘ u,v,fun S H => h _ ?_⟩
  intro i w
  rw [Submodule.mem_comap,proj_ten]
  exact H i w

#print axioms proj_ten
#print axioms proj_cell
#print axioms project
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
