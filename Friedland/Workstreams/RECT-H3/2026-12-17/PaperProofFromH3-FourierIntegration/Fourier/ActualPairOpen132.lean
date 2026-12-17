import ActualPairDefect132
import ActualPairScreen132
import ActualRadialOpen132
import FourierStationaryHandoff129
import LinkedProjection28

/-! Produce the actual nonstationary polynomial word from rank failure
and the verified stationary-Fourier open, not from a separate assumption
of genuine tangent dependence. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Submodule Module
open scoped Nat BigOperators
noncomputable section
variable {r a b c : ℕ}

theorem complexSpan_of_rawSurj132 (z : Marks r a b c → ℂ)
    (hz : Function.Surjective ((rawJac r a b c).map (eval z)).mulVec) :
    ComplexSpan a b c r := by
  refine ⟨xAt z,yAt z,(fun t k => z (.inr (t,k))),?_⟩
  intro T
  obtain ⟨v,hv⟩ := hz (fun (i,j,k) => T i j k)
  refine ⟨fun t i => v (t,.inl i),fun t j => v (t,.inr (.inl j)),
    fun t k => v (t,.inr (.inr k)),?_⟩
  intro i j k
  have he := congrFun (congrFun (jac_slice z v k) j) i
  have hr : ((rawJac r a b c).map (eval z)).mulVec v (i,j,k) = T i j k :=
    congrFun hv (i,j,k)
  rw [← hr,he]
  simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro t _
  change z (.inr (t,k)) * (yAt z t j*v (t,.inl i) + v (t,.inr (.inl j))*xAt z t i) +
    v (t,.inr (.inr k)) * (yAt z t j*xAt z t i) = _
  ring

theorem raw_rank_defect_of_no_grid132 (hbad : ¬ GridSpan a b c r)
    (z : Marks r a b c → ℂ) :
    Gale.rankC ((rawJac r a b c).map (eval z)) < a*b*c := by
  let D := ((rawJac r a b c).map (eval z)).mulVecLin
  have hd : finrank ℂ (TensorIndex a b c → ℂ) = a*b*c := by simp [Nat.mul_assoc]
  have hn : LinearMap.range D ≠ ⊤ := by
    intro h
    exact hbad (grid_of_complex (complexSpan_of_rawSurj132 z (LinearMap.range_eq_top.mp h)))
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,hd] at hlt
  exact hlt

theorem strict_screen_room132 (h : Strict a b c) :
    expected a b c - 1 ≤ (a-1)*(b-1) := by
  have ha := h.first
  have hab := h.ordered₁
  have hc := h.upper
  have ep : L a b + (Upper a b + 1) = a*b := by
    unfold Upper L
    have he : ((a-1)+1)*((b-1)+1)=a*b :=
      by rw [show a-1+1=a by omega, show b-1+1=b by omega]
    rw [←he,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  have hw : expected a b c ≤ Upper a b + 1 := by
    unfold expected
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mpr
    rw [show a+b+c-2=L a b+c by unfold L; omega,←ep,Nat.add_mul,Nat.add_mul (L a b) c,
      Nat.mul_comm c]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  change expected a b c - 1 ≤ Upper a b
  omega

theorem strict_radial_room132 (h : Strict a b c) : expected a b c ≤ a*b := by
  have ha := h.first
  have hb := h.ordered₁
  unfold expected
  apply (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mpr
  rw [Nat.mul_comm (a*b) c]
  exact Nat.mul_le_mul_right _ (by omega)

theorem actual_pair_open_of_defect132 (i : Fin a) (j : Fin b) (hroom : r-1 ≤ (a-1)*(b-1))
    (hrad : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l))))
    (hbudget : a*b*c ≤ r*(a+b+c-2))
    (hbad : ∀ z : Marks r a b c → ℂ, Gale.rankC ((rawJac r a b c).map (eval z)) < a*b*c) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∃ v : Velocity r a b c → ℂ, ((rawJac r a b c).map (eval z)).mulVec v = 0 ∧
        ∃ i, (allRadials z).mkQ (actual z i v) ≠ 0) := by
  apply (hrad.and (transverse_open132 i j hroom)).mono
  rintro z ⟨hr,htran⟩
  exact actual_pair_of_rank_defect132 z hr htran hbudget (hbad z)

theorem strict_actual_pair_open132 (h : Strict a b c) (hfail : ¬ GridSpan a b c (expected a b c)) :
    Contact.Generic (fun z : Marks (expected a b c) a b c → ℂ =>
      ∃ v : Velocity (expected a b c) a b c → ℂ,
        ((rawJac (expected a b c) a b c).map (eval z)).mulVec v = 0 ∧
        ∃ i, (allRadials z).mkQ (actual z i v) ≠ 0) := by
  have ha := h.first
  have hb := h.ordered₁
  apply actual_pair_open_of_defect132 (⟨0,by omega⟩ : Fin a) (⟨0,by omega⟩ : Fin b)
    (strict_screen_room132 h) (actual_radial_open132 (strict_radial_room132 h))
    _ (raw_rank_defect_of_no_grid132 hfail)
  unfold expected
  rw [Nat.mul_comm (a*b*c ⌈/⌉ (a+b+c-2))]
  exact (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mp le_rfl

def ActualFirstWord132 (r a b c : ℕ) : Prop :=
    ∃ w : Velocity r a b c → MvPolynomial (Marks r a b c) ℂ,
      (∀ x g, eval (x ∘ markAction a b c g) ∘ w = (eval x ∘ w) ∘ velAction a b c g) ∧
      (∀ x, ((rawJac r a b c).map (eval x)).mulVec (eval x ∘ w) = 0) ∧
      (∃ (z : Marks r a b c → ℂ) (i : Fin r), xAt z i ≠ 0 ∧
        (fun j => eval z (w (i,.inl j))) ∉ span ℂ {xAt z i})

theorem strict_actual_first_word132 (h : Strict a b c) (hfail : ¬ GridSpan a b c (expected a b c))
    (hcode : FourierCodeOpen129 (expected a b c) a b c) :
    ActualFirstWord132 (expected a b c) a b c :=
  nonstationary_word_from_code129 hcode (strict_actual_pair_open132 h hfail)
    (actual_radial_open132 (strict_radial_room132 h))
    (max_rank28 (rawJac (expected a b c) a b c))

#print axioms actual_pair_open_of_defect132
#print axioms strict_actual_pair_open132
#print axioms strict_actual_first_word132
end
end RectangularH3.FortyEight.Mixed
