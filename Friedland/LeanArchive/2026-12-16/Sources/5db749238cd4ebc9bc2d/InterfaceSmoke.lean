import SmallModGrid
import Mathlib.Tactic.FinCases

/-!
# End-to-end kernel replay of an eight-row smoke certificate

The coordinate points (e₀,e₀,e₀) and (e₁,e₁,e₁) give disjoint sets of
four coordinate derivative columns. We split the target by its first tensor
coordinate, and check only the two 8-by-4 maps of selected columns. This smoke
test does not assert any new admissible H3 format.
-/

namespace RectangularH3.ProjectedExample

open Matrix

local instance : Fact (1 < 5) := ⟨by decide⟩
local instance : DecidableEq (ZMod 5) := ZMod.decidableEq 5
abbrev F := ZMod 5
abbrev I := TensorIndex 2 2 2
abbrev J := ArmIndex 2 2 2 2
abbrev W := Fin 2 × Fin 2

def x (t i : Fin 2) : F := if t = i then 1 else 0

def chosen (k : Fin 2) (ij : W) : J :=
  if k = ij.1 then (k, .inr (.inr ij.2))
  else if k = ij.2 then (k, .inr (.inl ij.1))
  else (ij.1, .inl k)

def source (k : Fin 2) : Matrix J W F :=
  fun j v => if j = chosen k v then 1 else 0

def target (k : Fin 2) : Matrix I W F :=
  fun (i,j,l) v => if i = k ∧ (j,l) = v then 1 else 0

theorem source_lifts (k : Fin 2) :
    tangentMatrix x x x * source k = target k := by
  ext ⟨a,b,c⟩ ⟨u,v⟩
  have hone : (tangentMatrix x x x * source k) (a,b,c) (u,v) =
      tangentMatrix x x x (a,b,c) (chosen k (u,v)) := by
    simp [Matrix.mul_apply, source, mul_ite]
  rw [hone]
  by_cases hku : k = u
  · subst u
    by_cases ha : a = k <;> by_cases hb : b = k <;> by_cases hc : c = v <;>
      simp [chosen, tangentMatrix, x, target, ha, hb, hc, eq_comm]
    all_goals omega
  · by_cases hkv : k = v
    · subst v
      by_cases ha : a = k <;> by_cases hb : b = u <;> by_cases hc : c = k <;>
        simp [chosen, tangentMatrix, x, target, hku, ha, hb, hc, eq_comm]
      all_goals omega
    · have huv : u = v := by omega
      subst v
      by_cases ha : a = k <;> by_cases hb : b = u <;> by_cases hc : c = u <;>
        simp [chosen, tangentMatrix, x, target, hku, ha, hb, hc, eq_comm]
      all_goals omega

def extract : (I → F) →ₗ[F] W → F where
  toFun f := fun (j,k) => f (0,j,k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem target_action (k i : Fin 2) (f : W → F) (v : W) :
    (target k).mulVec f (i,v.1,v.2) = if i = k then f v else 0 := by
  classical
  by_cases h : i = k
  · change (∑ j, (if i=k ∧ v=j then 1 else 0 : F) * f j) = _
    simp [h, ite_mul, Finset.sum_ite_eq]
  · change (∑ j, (if i=k ∧ v=j then 1 else 0 : F) * f j) = _
    simp [h]

theorem extract_target_one : LinearMap.range (target 1).mulVecLin = LinearMap.ker extract := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    change extract ((target 1).mulVec g) = 0
    funext ⟨j,k⟩
    change (target 1).mulVec g (0,j,k) = 0
    rw [target_action 1 0 g (j,k)]
    simp
  · intro h
    have h' : extract f = 0 := h
    refine ⟨fun (j,k) => f (1,j,k), ?_⟩
    funext ⟨i,j,k⟩
    change (target 1).mulVec (fun (j,k) => f (1,j,k)) (i,j,k) = f (i,j,k)
    rw [target_action 1 i _ (j,k)]
    fin_cases i
    · have h0 := congrFun h' (j,k)
      simpa [extract] using h0.symm
    · simp

theorem front_surjective : Function.Surjective (extract.comp (tangentMatrix x x x).mulVecLin) := by
  intro v
  refine ⟨(source 0).mulVec v, ?_⟩
  change extract ((tangentMatrix x x x).mulVec ((source 0).mulVec v)) = v
  rw [Matrix.mulVec_mulVec, source_lifts 0]
  funext ⟨j,k⟩
  change (target 0).mulVec v (0,j,k) = v (j,k)
  rw [target_action 0 0 v (j,k), if_pos rfl]

theorem residual_lifts :
    (tangentMatrix x x x).mulVecLin.comp (source 1).mulVecLin =
      (target 1).mulVecLin.comp LinearMap.id := by
  rw [← Matrix.mulVecLin_mul, source_lifts 1, LinearMap.comp_id]

/-- A literal check of the projected interface with independent front and
residual column maps. Proves a symbolic sparse column identity; no native reduction. -/
theorem grid_two_cube : GridSpan 2 2 2 2 :=
  grid_of_mod_projected_tangent x x x extract (target 1).mulVecLin
    (source 1).mulVecLin LinearMap.id front_surjective extract_target_one
    residual_lifts Function.surjective_id

/-- The same certificate also verifies the direct representative branch;
the five residues already belong to the 17-point coordinate grid. -/
theorem grid_two_cube_small_modulus : GridSpan 2 2 2 2 :=
  grid_of_mod_projected_tangent_of_modulus_le (by decide) x x x extract (target 1).mulVecLin
    (source 1).mulVecLin LinearMap.id front_surjective extract_target_one
    residual_lifts Function.surjective_id

#print axioms grid_two_cube
#print axioms grid_two_cube_small_modulus

end RectangularH3.ProjectedExample
