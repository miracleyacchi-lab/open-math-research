import EvenDivisorMixedPhysical1630
import FourTwoPlaneSlice1405
namespace RectangularH3.EvenDivisor
open scoped BigOperators Matrix
open Matrix RectangularH3.Four.V24
noncomputable section
/-- Actual arbitrary third direction and actual own-third vanishing
for one labelled plane, from its global literal tangent arms. -/
theorem physical_own_plane1716 {a B c m r : ℕ}
    (J : Fin m ↪ Fin r) (t : Fin m → ℂ) (ht : Function.Injective t)
    (e : Fin 2 → Fin a → ℂ) (x : Fin r → Fin a → ℂ)
    (y : Fin r → Fin B → ℂ) (z : Fin r → Fin c → ℂ)
    (hX : ∀ i h, x (J i) h=e 0 h+t i*e 1 h)
    (hY : Function.Surjective (Matrix.of (fun v i => y (J i) v)).mulVec)
    (Φ : (TensorIndex a B c → ℂ) →ₗ[ℂ] ℂ)
    (hAnn : ∀ w, Φ ((tangentMatrix x y z).mulVec w)=0) :
    let C := fun (Z : Fin c → ℂ) (p : Fin 2 × Fin B) =>
      Φ (fun (h,b,j) => e p.1 h * (Pi.single p.2 (1 : ℂ) : Fin B → ℂ) b * Z j)
    (∀ i, C (z (J i))=0) ∧
      ∀ Z i, dotProduct (C Z) (fun p=>pairMatrix1302 t (fun j=>y (J j)) p i)=0 := by
  classical
  dsimp only
  let C := fun (Z : Fin c → ℂ) (p : Fin 2 × Fin B) =>
      Φ (fun (h,b,j) => e p.1 h * (Pi.single p.2 (1 : ℂ) : Fin B → ℂ) b * Z j)
  change (∀ i, C (z (J i))=0) ∧ _
  have hContract (Z : Fin c → ℂ) (s : Fin 2) (v : Fin B → ℂ) :
      (∑ b, C Z (s,b)*v b)=Φ (fun (h,b,j)=>e s h*v b*Z j) := by
    let f : TensorIndex a B c → ℂ := fun (h,b,j)=>e s h*v b*Z j
    let g : Fin B → TensorIndex a B c → ℂ :=
      fun d (h,b,j)=>e s h*(Pi.single d (1 : ℂ) : Fin B → ℂ) b*Z j
    have he : f=∑ d, v d • g d := by
      funext ⟨h,b,j⟩
      simp only [f,g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      simp [mul_ite,mul_comm,mul_left_comm]
    change _ = Φ f
    rw [he,map_sum]
    simp only [map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro b _
    change C Z (s,b)*v b = v b*C Z (s,b)
    ring
  have hA (i : Fin m) :
      Φ (fun (h,b,f) => e 1 h*y (J i) b*z (J i) f)=0 := by
    let w : ArmIndex a B c r → ℂ := fun (j,q) => if j=J i then
      match q with | .inl h => e 1 h | _ => 0 else 0
    have he : (tangentMatrix x y z).mulVec w = (fun (h,b,f) => e 1 h*y (J i) b*z (J i) f) := by
      funext ⟨h,b,f⟩
      rw [tangentMatrix_action]
      simp [w,ite_mul,mul_assoc]
    rw [←he]
    exact hAnn w
  have hB (i : Fin m) (v : Fin B) :
      C (z (J i)) (0,v)+t i*C (z (J i)) (1,v)=0 := by
    let w : ArmIndex a B c r → ℂ := Pi.single (J i,.inr (.inl v)) 1
    have he : (tangentMatrix x y z).mulVec w =
      (fun (h,b,f) => x (J i) h*(Pi.single v (1 : ℂ) : Fin B → ℂ) b*z (J i) f) := by
      funext ⟨h,b,f⟩
      simp [w,tangentMatrix,Matrix.col_apply,Pi.single_apply,eq_comm]
    have hx' := hAnn w
    rw [he] at hx'
    have hSplit : (fun (h,b,f) => x (J i) h*(Pi.single v (1 : ℂ) : Fin B → ℂ) b*z (J i) f) =
      (fun (h,b,f) => e 0 h*(Pi.single v (1 : ℂ) : Fin B → ℂ) b*z (J i) f) +
      t i • (fun (h,b,f) => e 1 h*(Pi.single v (1 : ℂ) : Fin B → ℂ) b*z (J i) f) := by
      funext ⟨h,b,f⟩
      dsimp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [hX]
      ring
    rw [hSplit,map_add,map_smul] at hx'
    exact hx'

  have hZ (Z : Fin c → ℂ) (i : Fin m) :
      Φ (fun (h,b,f)=>x (J i) h*y (J i) b*Z f)=0 := by
    let w : ArmIndex a B c r → ℂ := fun (j,q) => if j=J i then
      match q with | .inr (.inr f) => Z f | _ => 0 else 0
    have he : (tangentMatrix x y z).mulVec w =
      (fun (h,b,f)=>x (J i) h*y (J i) b*Z f) := by
      funext ⟨h,b,f⟩
      rw [tangentMatrix_action]
      simp [w,mul_ite,mul_assoc]
    rw [←he]
    exact hAnn w
  have hCombined (Z : Fin c → ℂ) (i : Fin m) :
      ∑ b, (C Z (0,b)+t i*C Z (1,b))*y (J i) b = 0 := by
    simp_rw [add_mul,mul_assoc]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hContract,hContract]
    have hh := hZ Z i
    have he : (fun (h,b,f)=>x (J i) h*y (J i) b*Z f) =
      (fun (h,b,f)=>e 0 h*y (J i) b*Z f) + t i • (fun (h,b,f)=>e 1 h*y (J i) b*Z f) := by
      funext ⟨h,b,f⟩
      dsimp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [hX]
      ring
    rw [he,map_add,map_smul] at hh
    exact hh
  refine ⟨?_,?_⟩
  · intro i
    refine two_plane_own_slice_zero1405 t ht (fun j=>y (J j)) hY i (C (z (J i))) ?_ (hB i) ?_
    · rw [hContract]
      exact hA i
    · exact hCombined _ 
  · intro Z i
    have hh := hCombined Z i
    simp only [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,pairMatrix1302,
      show (1:Fin 2)≠0 by decide,if_false,if_true,one_mul]
    simp_rw [add_mul,mul_assoc] at hh
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at hh
    rw [←hh]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
end
end RectangularH3.EvenDivisor
