import FourTwoPlaneSlice1405
import EvenDivisorMixedPhysical1630
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
/-- A per-plane third frame with the true own z_i as its first columns.
No requirement that differing planes share the same third basis. The
conormal, physical marks and external vectors are still shared. -/
theorem physical_pair_Q_frame_contraction1716 {a B c m n k l : ℕ}
    (κ : (Fin n ⊕ Fin l) ≃ Fin c) (Z : Fin c → Fin c → ℂ) (e : Fin 2 → Fin a → ℂ)
    (t : Fin m → ℂ) (y : Fin m → Fin B → ℂ)
    (Q : Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (hQ : Function.Surjective Q.mulVec)
    (hKer : LinearMap.range (pairMatrix1302 t y).mulVecLin = LinearMap.ker Q.mulVecLin)
    (Φ : (TensorIndex a B c → ℂ) →ₗ[ℂ] ℂ) :
    let C := fun (f : Fin c) (p : Fin 2 × Fin B) =>
      Φ (fun (h,b,j) => e p.1 h * (Pi.single p.2 (1 : ℂ) : Fin B → ℂ) b * Z f j)
    (∀ i, C (κ (.inl i)) = 0) →
    (∀ f j, dotProduct (C f) (fun w => pairMatrix1302 t y w j) = 0) →
    ∃ F : (Fin l → ℂ) →ₗ[ℂ] (Fin k → ℂ),
      ∀ h (v : Fin B → ℂ) (z : Fin c → ℂ),
        Φ (fun (a,b,k) => e h a * v b * (∑ f,z f * Z f k)) =
          dotProduct (F (fun j => z (κ (.inr j)))) (fun r => ∑ b, Q r (h,b) * v b) := by
  classical
  dsimp only
  let C := fun (f : Fin c) (p : Fin 2 × Fin B) =>
      Φ (fun (h,b,j) => e p.1 h * (Pi.single p.2 (1 : ℂ) : Fin B → ℂ) b * Z f j)
  intro hLead hPair
  change ∀ i, C (κ (.inl i)) = 0 at hLead
  change ∀ f j, dotProduct (C f) _ = 0 at hPair
  choose X hX using fun j : Fin l =>
    pair_annihilator_factors1405 Q t y hQ hKer (C (κ (.inr j))) (hPair _)
  let M : Matrix (Fin k) (Fin l) ℂ := fun r j => X j r
  refine ⟨M.mulVecLin, ?_⟩
  intro h v z
  let V : Fin 2 × Fin B → ℂ := fun p => if p.1=h then v p.2 else 0
  have hz (f : Fin c) : dotProduct (C f) V = ∑ b, C f (h,b) * v b := by
    simp only [dotProduct,Fintype.sum_prod_type,V,mul_ite,mul_zero]
    simp
  have hQV (r : Fin k) : Q.mulVec V r = ∑ b, Q r (h,b) * v b := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,V,mul_ite,mul_zero]
    simp
  have he : (fun (a,b,k) => e h a * v b * (∑ f,z f * Z f k)) =
      ∑ f : Fin c, ∑ b : Fin B, (z f * v b) •
        (fun (i,j,k) => e h i * (Pi.single b (1 : ℂ) : Fin B → ℂ) j * Z f k) := by
    funext ⟨i,j,k⟩
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp [mul_ite,mul_left_comm,mul_comm]
  rw [he,map_sum]
  simp only [map_sum,map_smul,smul_eq_mul]
  change (∑ f : Fin c, ∑ b : Fin B, z f * v b * C f (h,b)) = _
  have hr (f : Fin c) :
      (∑ b, z f * v b * C f (h,b)) = z f * dotProduct (C f) V := by
    rw [hz,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [hr]
  rw [←Equiv.sum_comp κ,Fintype.sum_sum_type]
  simp only [hLead,zero_dotProduct,mul_zero,Finset.sum_const_zero,zero_add,hX]
  change (∑ j : Fin l, z (κ (.inr j)) * dotProduct (X j) (Q.mulVec V)) =
    dotProduct (M.mulVec (fun j => z (κ (.inr j)))) _
  simp_rw [←hQV]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [M]
  ring
end
end RectangularH3.EvenDivisor
