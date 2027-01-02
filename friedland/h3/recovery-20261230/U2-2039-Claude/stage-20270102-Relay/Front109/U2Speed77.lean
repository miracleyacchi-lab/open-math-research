import U2Linked77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 26000
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {m p d h : ℕ}

/-- Equation (54), before the third factor. -/
def eval54 (Φ : C m →ₗ[ℂ] Y) (s v w : C m) (u : Fin m) : Y :=
  ∑ j ∈ univ.erase u, (w j * ((v j-v u)/(s j-s u))) • Φ (Pi.single j (1:ℂ))

def speed (p : ℕ) (η : ℂ) : C m := fun j => if j.val<p then 0 else η⁻¹
def Supp (p : ℕ) (w : C m) : Prop := ∀ j : Fin m, p≤j.val → w j=0

theorem sumAxes (Φ : C m →ₗ[ℂ] Y) (w : C m) :
    ∑ j : Fin m, w j • Φ (Pi.single j (1:ℂ)) = Φ w := by
  have a : ∑ j : Fin m, w j • Pi.single j (1:ℂ) = w := by
    ext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  simpa only [map_sum,map_smul] using congrArg Φ a

theorem eval54_diag (Φ : C m →ₗ[ℂ] Y) (s v w : C m) (u : Fin m) :
    eval54 Φ s v w u = Φ (fun j => w j * ((v j-v u)/(s j-s u))) := by
  rw [←sumAxes]
  unfold eval54
  rw [←add_sum_erase univ _ (mem_univ u)]
  simp

/-- At any basic point the component headed to B vanishes identically. -/
theorem basic54 (Φ : C m →ₗ[ℂ] Y) (s w : C m) (u : Fin m) (η : ℂ)
    (hw : Supp p w) (hu : u.val<p) : eval54 Φ s (speed p η) w u = 0 := by
  rw [eval54_diag,← Φ.map_zero]
  congr 1
  funext j
  by_cases he : j.val<p
  · simp [speed,hu,he]
  simp [hw j (by omega)]

theorem outer54 (Φ : C m →ₗ[ℂ] Y) (s w : C m) (u : Fin m) (η : ℂ)
    (hw : Supp p w) (hu : p≤u.val) :
    eval54 Φ s (speed p η) w u =
      (-η⁻¹) • Φ (diagonal (weight s (s u)) w) := by
  rw [eval54_diag,←map_smul]
  congr 1
  funext j
  by_cases he : j.val<p
  · simp [speed,he,Nat.not_lt.mpr hu,diagonal,weight,div_eq_mul_inv]
    ring
  simp [diagonal,hw j (by omega)]

/-- At nonzero speed parameter the normalised B column is independent of η. -/
theorem normal54 (Φ : C m →ₗ[ℂ] Y) (s w : C m) (u : Fin m) (η : ℂ)
    (hw : Supp p w) (hu : p≤u.val) (ne : η≠0) :
    η • eval54 Φ s (speed p η) w u = -Φ (diagonal (weight s (s u)) w) := by
  rw [outer54 Φ s w u η hw hu,smul_smul,mul_neg,mul_inv_cancel₀ ne,neg_smul,one_smul]

/-- Moving the non-basic slopes, including their final coalescence, changes
    the value only through the slope at the evaluation point. -/
theorem move54 (Φ : C m →ₗ[ℂ] Y) (s s' w : C m) (u : Fin m) (η : ℂ)
    (hw : Supp p w) (hu : p≤u.val) (ne : η≠0) (eq : ∀ i : Fin m,i.val<p → s' i=s i) :
    η • eval54 Φ s' (speed p η) w u = -Φ (diagonal (weight s (s' u)) w) := by
  rw [normal54 Φ s' w u η hw hu ne]
  have h : diagonal (weight s' (s' u)) w=diagonal (weight s (s' u)) w := by
    funext j
    by_cases e : j.val<p
    · simp [weight,diagonal,eq j e]
    simp [diagonal,hw j (by omega)]
  rw [h]

#print axioms basic54
#print axioms normal54
#print axioms move54
end
end RectangularH3.U2Jan.High77
