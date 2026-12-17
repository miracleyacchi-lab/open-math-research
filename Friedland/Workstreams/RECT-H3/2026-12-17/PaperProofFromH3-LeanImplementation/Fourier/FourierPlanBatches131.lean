import FourierLiteralAllocation129
import FourierIntegralUnderload131

/-! Connect the exact scalar allocation to actual disjoint third slots
and actual selected arm labels. Only the positive-residue local geometry
is passed as a premise. -/
namespace RectangularH3.FortyEight.Mixed
open RectangularH3.FortyEight.Mixed.Fourier129 Integral130 MvPolynomial Matrix
noncomputable section

namespace FourierAllocation129
variable {a b c : ℕ} (P : FourierAllocation129 a b c)

def owner131 (t : Fin (expected a b c)) : Fin P.n := (P.labels.symm t).1
def slice131 (k : Fin c) : Fin P.n := (P.third.symm k).1

private def fibreOfSigma {I F : Type*} {B : I → Type*} [DecidableEq I]
    (e : (Σ i, B i) ≃ F) (i : I) :
    B i ≃ {f : F // (e.symm f).1 = i} :=
  Equiv.ofBijective (fun b => ⟨e ⟨i,b⟩,by simp⟩) (by
    constructor
    · intro b d h
      have he : (⟨i,b⟩ : Σ j, B j) = ⟨i,d⟩ :=
        e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj he).2
    · rintro ⟨f,h⟩
      rcases he : e.symm f with ⟨j,v⟩
      have hj : j = i := by simpa only [he] using h
      subst j
      refine ⟨v,Subtype.ext ?_⟩
      exact (congrArg e he).symm.trans (e.apply_symm_apply f))

def slots131 (i : Fin P.n) : Fin (P.width i) ≃ Slices P.slice131 i :=
  fibreOfSigma P.third i
def labelsAt131 (i : Fin P.n) : Fin (P.load i) ≃ Labels P.owner131 i :=
  fibreOfSigma P.labels i

def rem131 (i : Fin P.n) : ℕ :=
  FourierCap129 a b c (P.width i) % P.width i

theorem cap_split131 (i : Fin P.n) :
    FourierCap129 a b c (P.width i) =
      (deficit a b c / b) * P.width i + P.rem131 i := by
  have h := Nat.mod_add_div (FourierCap129 a b c (P.width i)) (P.width i)
  rw [P.quotient i] at h
  simpa only [rem131,Nat.add_comm,Nat.mul_comm] using h.symm

theorem rem_lt131 (i : Fin P.n) : P.rem131 i < P.width i :=
  Nat.mod_lt _ (P.width_pos i)

theorem integral_batch_of_plan131 (ha : 10 ≤ a) (hab : a ≤ b)
    (i : Fin P.n) (hs : P.rem131 i = 0) :
    ∃ pivot : Fin (expected a b c) → Fin b, ∃ z : Raw (expected a b c) a b c,
      Function.Injective
        ((literalBatchV P.owner131 P.slice131 i pivot).map
          (eval (supported P.owner131 P.slice131 z))).mulVec := by
  let q := deficit a b c / b
  let e := P.width i
  let r := expected a b c
  have hcap : FourierCap129 a b c e = q*e := by
    simpa [q,e,hs] using P.cap_split131 i
  have hqa : q ≤ a := by
    have h := P.legal i
    change 2*q+3 ≤ a ∨ (e<b ∧ q*e≤b ∧ q+3≤a) at h
    omega
  have hr : r ≤ a*b := by
    dsimp [r]
    rw [←fourier_rank_expected129 ha hab]
    exact Nat.sub_le _ _
  have hload : P.load i ≤ e*q :=
    (P.fits i).trans_eq (hcap.trans (Nat.mul_comm _ _))
  have hu : Fintype.card (Labels P.owner131 i) ≤ Fintype.card (Fin e × Fin q) := by
    rw [← Fintype.card_congr (P.labelsAt131 i)]
    simpa only [Fintype.card_prod,Fintype.card_fin] using hload
  obtain ⟨use⟩ := Function.Embedding.nonempty_of_card_le hu
  have hc : (q*e)*b ≤ e*(a*b-r) := by
    have h := P.cap_budget i
    rwa [hcap] at h
  have he : 0 < e := P.width_pos i
  have hfit : e*q ≤ r := by
    have h := P.cap_lt i
    rw [hcap,Nat.mul_comm q e] at h
    exact h.le
  have htail : r ≤ (a-q)*b := by
    rw [Nat.mul_comm q e, Nat.mul_assoc] at hc
    have hper : q*b ≤ a*b-r := Nat.le_of_mul_le_mul_left hc he
    have hsum : (a-q)*b+q*b = a*b := by
      rw [←Nat.add_mul,Nat.sub_add_cancel hqa]
    omega
  let d : Fin b := ⟨0,by omega⟩
  obtain ⟨z,hz⟩ := integral_underload_witness131 P.owner131 P.slice131 i
    (P.slots131 i) use d hfit hqa htail
  exact ⟨fun _ => d,z,hz⟩

theorem code_open_of_positive_batches131 (ha : 10 ≤ a) (hab : a ≤ b)
    (hpositive : ∀ i, 0 < P.rem131 i →
      ∃ pivot : Fin (expected a b c) → Fin b, ∃ z : Raw (expected a b c) a b c,
        Function.Injective
          ((literalBatchV P.owner131 P.slice131 i pivot).map
            (eval (supported P.owner131 P.slice131 z))).mulVec) :
    Contact.Generic (fun z : Raw (expected a b c) a b c => Function.Injective (codedSecond z)) := by
  apply generic_coded_of_individual_supported P.owner131 P.slice131
  intro i
  by_cases h : P.rem131 i = 0
  · exact P.integral_batch_of_plan131 ha hab i h
  · exact hpositive i (Nat.pos_of_ne_zero h)

#print axioms integral_batch_of_plan131
#print axioms code_open_of_positive_batches131
end FourierAllocation129
end
end RectangularH3.FortyEight.Mixed
