import PacketCharts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Reverse cyclic conditioning: the donor step (SPLIT_LADDER §4)

The previous rows in each slot are fixed. The donor coefficient lists
may have different widths and overlap from slot to slot. If every list
is independent before receiving projection and every slot has capacity,
one middle matrix simultaneously preserves row independence in all slots.
This is an existence theorem, not a conditional test for joint rank.
-/
namespace RectangularH3.Packet

open Matrix MvPolynomial

noncomputable section

variable {k m p n : ℕ}

def stackRows {R : Type*} (B : Matrix (Fin p) (Fin k) R) (D : Matrix (Fin n) (Fin k) R) :
    Matrix (Fin p ⊕ Fin n) (Fin k) R := Matrix.of (Sum.elim B D)

theorem stackRows_mulVec (B : Matrix (Fin p) (Fin k) ℂ) (D : Matrix (Fin n) (Fin k) ℂ)
    (x : Fin k → ℂ) : (stackRows B D).mulVec x = Sum.elim (B.mulVec x) (D.mulVec x) := by
  funext i
  cases i <;> rfl

/-- Choose n independent restrictions to the previously unused directions. -/
theorem fresh_rows (B : Matrix (Fin p) (Fin k) ℂ)
    (hb : Function.Surjective B.mulVec) (hw : p + n ≤ k) :
    ∃ D : Matrix (Fin n) (Fin k) ℂ, Function.Surjective (stackRows B D).mulVec := by
  let F := B.toLin'
  have hf : Function.Surjective F := hb
  have he := LinearMap.finrank_range_add_finrank_ker F
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at he
  have hn : n ≤ Module.finrank ℂ (LinearMap.ker F) := by omega
  let K := LinearMap.ker F
  let e := (Module.finBasis ℂ K).equivFun
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective K.subtype
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  let D : (Fin k → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v i => e (L v) (Fin.castLE hn i)
      map_add' := by intro u v; simp [map_add]; rfl
      map_smul' := by intro t v; simp [map_smul]; rfl }
  have hd : ∀ z : Fin n → ℂ, ∃ v, B.mulVec v = 0 ∧ D v = z := by
    intro z
    obtain ⟨w,hw'⟩ := (Fin.castLE_injective hn).surjective_comp_right z
    let v := e.symm w
    refine ⟨K.subtype v, v.property, ?_⟩
    have hLv : L (K.subtype v) = v := LinearMap.congr_fun hL v
    change (fun i => e (L (K.subtype v)) (Fin.castLE hn i)) = z
    rw [hLv,show e v = w from e.apply_symm_apply w]
    exact hw'
  refine ⟨LinearMap.toMatrix' D,?_⟩
  intro z
  obtain ⟨u,hu⟩ := hb (fun i => z (.inl i))
  obtain ⟨v,hv,hdv⟩ := hd ((fun i => z (.inr i)) - D u)
  refine ⟨u+v,?_⟩
  rw [stackRows_mulVec,mulVec_add,hu,hv,add_zero,← Matrix.toLin'_apply,
    Matrix.toLin'_toMatrix',map_add,hdv,add_sub_cancel]
  funext i
  cases i <;> rfl

theorem slot_witness (B : Matrix (Fin p) (Fin k) ℂ)
    (A : Matrix (Fin n) (Fin m) ℂ)
    (hb : Function.Surjective B.mulVec) (ha : Function.Surjective A.mulVec)
    (hw : p + n ≤ k) :
    ∃ Y : Matrix (Fin m) (Fin k) ℂ, Function.Surjective (stackRows B (A * Y)).mulVec := by
  obtain ⟨D,hD⟩ := fresh_rows B hb hw
  obtain ⟨T,hT⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp ha
  exact ⟨T*D,by rw [← Matrix.mul_assoc,hT,Matrix.one_mul]; exact hD⟩

abbrev SlotsVar (m k : ℕ) := Fin m × Fin k
def middleMatrix (y : SlotsVar m k → ℂ) : Matrix (Fin m) (Fin k) ℂ :=
  Matrix.of (fun i j => y (i,j))

theorem slot_chart (B : Matrix (Fin p) (Fin k) ℂ)
    (A : Matrix (Fin n) (Fin m) ℂ)
    (hb : Function.Surjective B.mulVec) (ha : Function.Surjective A.mulVec)
    (hw : p + n ≤ k) :
    Chart (fun y => Function.Surjective (stackRows B (A * middleMatrix y)).mulVec) := by
  let Y : Matrix (Fin m) (Fin k) (MvPolynomial (SlotsVar m k) ℂ) :=
    Matrix.of (fun i j => X (i,j))
  let M := stackRows (B.map (C : ℂ →+* MvPolynomial (SlotsVar m k) ℂ)) (A.map C * Y)
  have hM (y : SlotsVar m k → ℂ) :
      M.map (eval y) = stackRows B (A * middleMatrix y) := by
    have hA : (A.map (C : ℂ →+* MvPolynomial (SlotsVar m k) ℂ)).map (eval y) = A := by
      ext; simp
    have hY : Y.map (eval y) = middleMatrix y := by
      ext; simp [Y,middleMatrix]
    ext (i|i) j
    · change eval y (C (B i j)) = B i j
      rw [eval_C]
    change ((A.map C * Y).map (eval y)) i j = _
    rw [Matrix.map_mul,hA,hY]
    rfl
  obtain ⟨Z,hZ⟩ := slot_witness B A hb ha hw
  let y₀ : SlotsVar m k → ℂ := fun ij => Z ij.1 ij.2
  have h₀ : Function.Surjective (M.map (eval y₀)).mulVec := by rw [hM]; exact hZ
  exact (chart_surjective M y₀ h₀).mono fun y hy => by rwa [hM] at hy

theorem simultaneous_slots {ι : Type*} [Fintype ι] {p n : ι → ℕ}
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ) (A : ∀ i, Matrix (Fin (n i)) (Fin m) ℂ)
    (hb : ∀ i, Function.Surjective (B i).mulVec)
    (ha : ∀ i, Function.Surjective (A i).mulVec)
    (hw : ∀ i, p i + n i ≤ k) :
    ∃ Y : Matrix (Fin m) (Fin k) ℂ, ∀ i, Function.Surjective
      (stackRows (B i) (A i * Y)).mulVec := by
  have h : Chart (fun y : SlotsVar m k → ℂ => ∀ i,
      Function.Surjective (stackRows (B i) (A i * middleMatrix y)).mulVec) :=
    Chart.all fun i => slot_chart (B i) (A i) (hb i) (ha i) (hw i)
  obtain ⟨y,hy⟩ := h.ex
  exact ⟨middleMatrix y,hy⟩

end

#print axioms fresh_rows
#print axioms slot_chart
#print axioms simultaneous_slots

end RectangularH3.Packet
