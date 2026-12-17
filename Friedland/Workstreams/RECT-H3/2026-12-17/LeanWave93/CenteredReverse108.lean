import PacketFibre

/-! Exact two-donor middle-fibre step for CENTERED §1 and
SPLIT_LADDER §4. The primary's tests and the secondary's actual
next projection are not made independently. -/
namespace RectangularH3.Centered
open Matrix

variable {ι : Type*} [Fintype ι]
variable {b k m n s h₁ h₂ : ℕ} {p q : ι → ℕ}

/-- Fix the receiving quotient Q. Primary middle columns Y are first
chosen on the original full-map fibre. Secondary middle columns Z
then move along the actual dominant primary fibre: Z F₂ is untouched,
provided Y F₂=0. At every chosen slot the two coefficient arrays are
combined using one Y and one Z, not one matrix per slot. -/
theorem two_conditional_donors
    (A : ∀ i, Matrix (Fin (p i)) (Fin m) ℂ)
    (B : ∀ i, Matrix (Fin (q i)) (Fin n) ℂ)
    (hA : ∀ i, Function.Surjective (A i).mulVec)
    (hB : ∀ i, Function.Surjective (B i).mulVec)
    (hslot : ∀ i, p i + q i ≤ k)
    (Y₀ : Matrix (Fin m) (Fin b) ℂ)
    (Z₀ : Matrix (Fin n) (Fin b) ℂ)
    (hY : Function.Surjective Y₀.mulVec)
    (hZ : Function.Surjective Z₀.mulVec)
    (U : Matrix (Fin s) (Fin b) ℂ)
    (F₁ : Matrix (Fin b) (Fin h₁) ℂ)
    (F₂ : Matrix (Fin b) (Fin h₂) ℂ)
    (Q : Matrix (Fin b) (Fin k) ℂ)
    (hU : U*F₁ = 0)
    (hQ : ∃ L : Matrix (Fin k) (Fin s) ℂ, L*(U*Q)=1)
    (old_second : Y₀*F₂=0) (step_second : U*F₂=0)
    (width : k ≤ m) :
    ∃ (Y : Matrix (Fin m) (Fin b) ℂ) (Z : Matrix (Fin n) (Fin b) ℂ),
      Y*F₁=Y₀*F₁ ∧ Z*F₂=Z₀*F₂ ∧
        Function.Surjective Y.mulVec ∧ Function.Surjective Z.mulVec ∧
      ∀ i, Function.Surjective
        (Packet.stackRows (A i*(Y*Q)) (B i*(Z*Q))).mulVec := by
  classical
  -- First pass: the primary alone fills its local quota, while its
  -- projected matrix still has full receiving row span.
  let zero₀ : ∀ _ : ι, Matrix (Fin 0) (Fin k) ℂ := fun _ => 0
  have hzero (i : ι) : Function.Surjective (zero₀ i).mulVec :=
    fun y => ⟨0,funext fun j => Fin.elim0 j⟩
  have hw (i : ι) : 0 + p i ≤ k :=
    le_trans (by omega : 0 + p i ≤ p i + q i) (hslot i)
  let X := fun V : Matrix (Fin m) (Fin k) ℂ =>
    ∀ i, Function.Surjective (Packet.stackRows (zero₀ i) (A i * V)).mulVec
  have c : Packet.Chart (fun y : Packet.SlotsVar m k → ℂ => X (Packet.middleMatrix y)) :=
    Packet.Chart.all fun i => Packet.slot_chart (zero₀ i) (A i) (hzero i) (hA i) (hw i)
  have hp := Packet.pull_projected Y₀ U Q hQ
    (A := fun V => Packet.farRank V ∧ X V) ((Packet.far_chart m k).pair c)
  obtain ⟨t,tY,tF,tQ⟩ := ((Packet.raw_chart Y₀ U hY).pair hp).ex
  let Y := Packet.atFibre Y₀ U t
  have hkeep : Y*F₁=Y₀*F₁ := by
    unfold Y Packet.atFibre
    rw [Matrix.add_mul,Matrix.mul_assoc _ U F₁,hU,Matrix.mul_zero,add_zero]
  have hkill : Y*F₂=0 := by
    unfold Y Packet.atFibre
    rw [Matrix.add_mul,Matrix.mul_assoc _ U F₂,step_second,
      Matrix.mul_zero,add_zero,old_second]
  have hfirst (i : ι) : Function.Surjective (A i * (Y*Q)).mulVec := by
    intro y
    let v : Fin 0 ⊕ Fin (p i) → ℂ := Sum.elim (Fin.elim0 : Fin 0 → ℂ) y
    obtain ⟨w,hw⟩ := tQ i v
    refine ⟨w,?_⟩
    funext j
    have e := congrFun hw (.inr j)
    simp only [Packet.stackRows_mulVec,Sum.elim_inr,v] at e
    exact e
  -- Second pass: freedom lives inside the already chosen primary's
  -- span so all its previous equations remain unchanged.
  obtain ⟨Z,hZkeep,hZrank,_,hjoin⟩ := Packet.strong_conditioned_slots
    (fun i => A i*(Y*Q)) B hfirst hB hslot Z₀ hZ Y F₂ Q hkill (tF width)
  exact ⟨Y,Z,hkeep,hZkeep,tY,hZrank,hjoin⟩

#print axioms two_conditional_donors
end RectangularH3.Centered
