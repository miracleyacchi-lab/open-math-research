import SixOnePivotCofactor140

/-! The actual omitted-label projection on two receiving quotient
line-complements, with common denominator clearing for the partial bus. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]
variable {n k l : ℕ} {J : Type*}

def linePivot (x y : Fin (k+1) → R) (a : Fin k) :=
  x 0*y a.succ-x a.succ*y 0

theorem linePivot_zero_iff (x y : Fin (k+1) → F) (hx : x 0≠0) :
    (∀ a,linePivot x y a=0) ↔ ∃ c : F,y=c • x := by
  constructor
  · intro h
    let c := y 0/x 0
    have hc : c*x 0=y 0 := div_mul_cancel₀ _ hx
    refine ⟨c,funext fun j => ?_⟩
    refine Fin.cases hc.symm (fun a => ?_) j
    change y a.succ=c*x a.succ
    have he := sub_eq_zero.mp (h a)
    apply (mul_left_cancel₀ hx)
    calc
      x 0*y a.succ = x a.succ*y 0 := he
      _ = x 0*(c*x a.succ) := by rw [← hc]; ring
  · rintro ⟨c,rfl⟩ a
    simp only [linePivot,Pi.smul_apply,smul_eq_mul]
    ring

def pivotChart (U : J → Fin (k+1) → R) (V : J → Fin (l+1) → R)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l) :
    Matrix (Fin n) (Fin (n+1)) R :=
  Matrix.of fun r j =>
    (E r).elim (fun a => linePivot (U i) (U (labels j)) a)
      (fun b => linePivot (V i) (V (labels j)) b)

def linearTarget (U : J → Fin (k+1) → R) (labels : Fin (n+1) → J)
    (w : Fin (n+1) → R) (a : Fin (k+1)) :=
  ∑ j,w j*U (labels j) a

theorem linePivot_linearTarget (U : J → Fin (k+1) → R)
    (i : J) (labels : Fin (n+1) → J) (w : Fin (n+1) → R) (a : Fin k) :
    linePivot (U i) (linearTarget U labels w) a =
      ∑ j,linePivot (U i) (U (labels j)) a*w j := by
  simp only [linePivot,linearTarget,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pivotChart_rows (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (w : Fin (n+1) → F) :
    (pivotChart U V i labels E).mulVec w=0 ↔
      (∀ a,linePivot (U i) (linearTarget U labels w) a=0) ∧
      (∀ b,linePivot (V i) (linearTarget V labels w) b=0) := by
  have h (r : Fin n) :
      (pivotChart U V i labels E).mulVec w r =
        (E r).elim (linePivot (U i) (linearTarget U labels w))
          (linePivot (V i) (linearTarget V labels w)) := by
    simp only [Matrix.mulVec,dotProduct,pivotChart,Matrix.of_apply]
    cases hh : E r with
    | inl a => exact (linePivot_linearTarget U i labels w a).symm
    | inr b => exact (linePivot_linearTarget V i labels w b).symm
  constructor
  · intro hz
    refine ⟨fun a => ?_,fun b => ?_⟩
    · simpa only [Equiv.apply_symm_apply,Sum.elim_inl,Pi.zero_apply] using
        (h (E.symm (Sum.inl a))).symm.trans (congrFun hz _)
    · simpa only [Equiv.apply_symm_apply,Sum.elim_inr,Pi.zero_apply] using
        (h (E.symm (Sum.inr b))).symm.trans (congrFun hz _)
  · rintro ⟨ha,hb⟩
    funext r
    rw [h]
    cases E r with
    | inl a => exact ha a
    | inr b => exact hb b

theorem pivotChart_kernel_iff (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (hU : U i 0≠0) (hV : V i 0≠0) (w : Fin (n+1) → F) :
    (pivotChart U V i labels E).mulVec w=0 ↔
      (∃ c : F,linearTarget U labels w=c • U i) ∧
      (∃ c : F,linearTarget V labels w=c • V i) := by
  rw [pivotChart_rows,linePivot_zero_iff _ _ hU,linePivot_zero_iff _ _ hV]

theorem pivotChart_map (U : J → Fin (k+1) → R) (V : J → Fin (l+1) → R)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l) (φ : R →+* S) :
    (pivotChart U V i labels E).map φ =
      pivotChart (fun j => φ ∘ U j) (fun j => φ ∘ V j) i labels E := by
  ext r j
  simp only [pivotChart,Matrix.map_apply,Matrix.of_apply]
  cases E r <;> simp [linePivot]

/-- Clear all slope denominators via products omitting one factor. This
formula uses the same weights for every receiving block. -/
def clearPivotPartial {d : ℕ} (s w v : Fin (n+1) → R) (v₀ : R)
    (Y : Fin (n+1) → Fin d → R) (a : Fin d) :=
  ∑ j,w j * (∏ h ∈ Finset.univ.erase j,s h) * (v j-v₀) * Y j a

theorem clearPivotPartial_eq {d : ℕ} (s w v : Fin (n+1) → F) (v₀ : F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) (hs : ∀ j,s j≠0) :
    clearPivotPartial s w v v₀ Y a =
      (∏ j,s j)*(∑ j,(w j/s j)*(v j-v₀)*Y j a) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  field_simp [hs j]

theorem clearPivotPartial_map {d : ℕ} (s w v : Fin (n+1) → R) (v₀ : R)
    (Y : Fin (n+1) → Fin d → R) (a : Fin d) (φ : R →+* S) :
    φ (clearPivotPartial s w v v₀ Y a) =
      clearPivotPartial (φ ∘ s) (φ ∘ w) (φ ∘ v) (φ v₀) (fun j => φ ∘ Y j) a := by
  simp [clearPivotPartial]

#print axioms linePivot_zero_iff
#print axioms pivotChart_kernel_iff
#print axioms pivotChart_map
#print axioms clearPivotPartial_eq
#print axioms clearPivotPartial_map
end
end RectangularH3.FirstAxes.SixOne
