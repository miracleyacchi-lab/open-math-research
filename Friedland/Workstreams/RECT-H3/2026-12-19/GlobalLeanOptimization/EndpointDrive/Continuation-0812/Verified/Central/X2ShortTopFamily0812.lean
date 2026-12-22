import X2ShortPhysicalFamily0812
namespace RectangularH3.X2
noncomputable section
open Matrix G29OneTarget
open scoped BigOperators
variable {a b c r : ℕ}
variable {B Q T W WP WC : Fin a→Type}
local notation "F" => Site0203 B Q T
local notation "Raw" => X2RawReceiver0134 ℂ (Fin a) (Fin b) (Fin c) B Q T W WP WC

abbrev ShortTopMark0812 (B Q T : Fin a→Type) (b c : ℕ) :=
  Σ u, ((Site0203 B Q T u × Fin c) ⊕ (Fin b × Site0203 B Q T u) ⊕
    (Site0203 B Q T u × Site0203 B Q T u))

def shortTopColumn0812 (R : Raw)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η θ ρ : ℂ)
    (m : ShortTopMark0812 B Q T b c) : TensorIndex a b c→ℂ :=
  let u := m.1
  let x (l : F u) (k : Fin a) := (Pi.single u (1:ℂ) : Fin a→ℂ) k +
    η*θ*ρ*shortTilt0812 R next outA outB σ η θ u l k
  let V := shortVel0812 R outA outB η u
  m.2.elim
    (fun q=>pureCyclic2258 (x q.1) ((R.donor u).y q.1) (Pi.single q.2 1))
    (Sum.elim
      (fun q=>pureCyclic2258 (x q.2) (Pi.single q.1 1) ((R.donor u).z q.2))
      (fun q=>pureCyclic2258 (fun k=>(Pi.single (next u) (1:ℂ) : Fin a→ℂ) k +
        θ*((V q.1 k-V q.2 k)/(σ u q.1-σ u q.2)))
        ((R.donor u).y q.1) ((R.donor u).z q.2)))

/-- All top-stripe columns have original labels and are inside the same
physical tangent when θ,ρ≠0. No static-kernel assertion at perturbed
parameters is used. -/
theorem short_top_column_mem0812 (R : Raw) (e : Fin r ≃ Σu,F u)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η θ ρ : ℂ)
    (hη : η≠0) (hθ : θ≠0) (hρ : ρ≠0) (hσ : ∀u,Function.Injective (σ u))
    (m : ShortTopMark0812 B Q T b c) :
    shortTopColumn0812 R next outA outB σ η θ ρ m ∈
      LinearMap.range (tangentMatrix (shortSiteX0812 R e next outA outB σ η θ ρ)
        (shortSiteY0812 R e) (shortSiteZ0812 R e)).mulVecLin := by
  classical
  rcases m with ⟨u,m⟩
  let p : F u→Fin r := fun h=>e.symm ⟨u,h⟩
  let x := shortSiteX0812 R e next outA outB σ η θ ρ
  let y := shortSiteY0812 R e
  let z := shortSiteZ0812 R e
  let V := shortVel0812 R outA outB η u
  let δ := η*θ*ρ
  have hδ : δ≠0 := mul_ne_zero (mul_ne_zero hη hθ) hρ
  have hY (l : F u) : y (p l)=(R.donor u).y l := by exact congrArg (fun q : Σu,F u => (R.donor q.1).y q.2) (e.apply_symm_apply ⟨u,l⟩)
  have hZ (l : F u) : z (p l)=(R.donor u).z l := by exact congrArg (fun q : Σu,F u => (R.donor q.1).z q.2) (e.apply_symm_apply ⟨u,l⟩)
  have hX (l : F u) (k : Fin a) : x (p l) k = (Pi.single u (1:ℂ) : Fin a→ℂ) k + δ *
      (σ u l * (Pi.single (next u) (1:ℂ) : Fin a→ℂ) k + θ * V l k) := by
    exact congrArg (fun q : Σu,F u => (Pi.single q.1 (1:ℂ) : Fin a→ℂ) k + δ * shortTilt0812 R next outA outB σ η θ q.1 q.2 k) (e.apply_symm_apply ⟨u,l⟩)
  change _ ∈ LinearMap.range (tangentMatrix x y z).mulVecLin
  rcases m with ⟨h,k⟩|(⟨l,h⟩|⟨h,k⟩)
  · have hh := tangent_column_mem2258 x y z (p h,.inr (.inr k))
    convert hh using 1
    funext ⟨i,l,j⟩
    simp [shortTopColumn0812,pureCyclic2258,tangentMatrix,hX,hY,Pi.single_apply,δ,V,shortTilt0812,mul_ite,mul_assoc]
    by_cases hEq : j=k
    · subst j; rfl
    · simp [hEq,Ne.symm hEq]
  · have hh := tangent_column_mem2258 x y z (p h,.inr (.inl l))
    convert hh using 1
    funext ⟨i,j,k⟩
    simp [shortTopColumn0812,pureCyclic2258,tangentMatrix,hX,hZ,Pi.single_apply,δ,V,shortTilt0812,mul_ite,mul_assoc]
    by_cases hEq : j=l
    · subst j; rfl
    · simp [hEq,Ne.symm hEq]
  · by_cases he : h=k
    · subst k
      simpa [shortTopColumn0812,hY,hZ] using first_arm_mem2258 x y z (p h) (Pi.single (next u) 1)
    · have hh := native_secant_col_mem2258 x y z (p h) (p k) (Pi.single u 1) (Pi.single (next u) 1)
        (V h) (V k) δ θ (σ u h) (σ u k) hδ (sub_ne_zero.mpr (fun e=>he (hσ u e))) (hX h) (hX k)
      simpa only [shortTopColumn0812,Sum.elim_inr,Sum.elim_inl,hY,hZ,V] using hh

#print axioms short_top_column_mem0812
end
end RectangularH3.X2
