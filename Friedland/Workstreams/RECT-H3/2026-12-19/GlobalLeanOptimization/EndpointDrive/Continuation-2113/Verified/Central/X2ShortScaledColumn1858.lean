import X2ShortPrimaryPhysicalRead1741
import X2ShortSecondaryEtaPolynomial1818

namespace RectangularH3.X2
open MvPolynomial

variable {K B E I J : Type*} [Field K] [Fintype B] [DecidableEq B] [DecidableEq E]

/-- Clear the actual whole-column η-scaled Q/WC branch of (54), using
one denominator for its simultaneous A and B contributions and the
physical next-owner correction. The second direction uses the original
evaluation label and its own z. At zero the A and correction blocks
really disappear; the B block is the literal secondary column. -/
theorem short_scaled_column1858
    (D : LiteralDonor0134 K B E I J) (shift : B⊕E → K) (h : E) (w : B→K)
    (a b : K) (corr : I×J → MvPolynomial (Fin 3) K)
    (hsep : ∀ l : B,D.slope (.inl l) ≠ D.slope (.inr h))
    (hs₀ : ∀ l : B,shift (.inl l) = 0) :
    let Dₜ (t : Fin 3→K) := {D with slope := fun l => D.slope l + t 0 * shift l}
    let L (t : Fin 3→K) (i : I×J) := t 0 *
      (a * primaryDifference0134 (Dₜ t) (.inr h) w i +
        b * ((∑ l : B, w l * ((0-(t 0)⁻¹)/((Dₜ t).slope (.inl l)-(Dₜ t).slope (.inr h))) *
          D.y (.inl l) i.1) * D.z (.inr h) i.2) + eval t (corr i))
    ∃ d : MvPolynomial (Fin 3) K, ∃ M : I×J → MvPolynomial (Fin 3) K,
      eval 0 d ≠ 0 ∧
      (∀ i, eval 0 (M i) = eval 0 d * (b * secondaryDifference0134 D (D.slope (.inr h)) h w i)) ∧
      ∀ (t : Fin 3→K), t 0 ≠ 0 → eval t d ≠ 0 → ∀ i, eval t (M i) = eval t d * L t i := by
  intro Dₜ L
  let q (l : B) : MvPolynomial (Fin 3) K :=
    if (.inl l : B⊕E) = .inr h then 1 else
      C (D.slope (.inl l)-D.slope (.inr h)) + X 0 * C (shift (.inl l)-shift (.inr h))
  let da := ∏ l,q l
  let ma : I×J → MvPolynomial (Fin 3) K := fun i =>
    (∑ l, C (w l * (D.speed (.inl l)-D.speed (.inr h)) * D.y (.inl l) i.1) *
      ∏ m ∈ Finset.univ.erase l, q m) * C (D.z (.inr h) i.2)
  have ha := short_primary_physical_read1741 D shift (.inr h) w (fun l _ => hsep l)
  change eval 0 da ≠ 0 ∧ (∀ i, eval 0 (ma i) = _) ∧
    (∀ t, eval t da ≠ 0 → ∀ i,eval t (ma i) = eval t da * primaryDifference0134 (Dₜ t) (.inr h) w i) at ha
  obtain ⟨db,mb,hb0,hbzero,hbRead⟩ :=
    short_secondary_eta_polynomial1818 D (D.slope (.inr h)) (shift (.inr h)) h w hsep
  let d := da*db
  let M (i : I×J) := X 0*(C a * ma i * db) + C b * mb i * da + d*X 0*corr i
  refine ⟨d,M,?_,?_,?_⟩
  · simpa only [d,map_mul] using mul_ne_zero ha.1 hb0
  · intro i
    simp only [d,M,map_mul,map_add,eval_X,eval_C,Pi.zero_apply,zero_mul,add_zero,
      mul_zero,hbzero]
    ring
  · intro t ht hd i
    change eval t (da*db) ≠ 0 at hd
    rw [map_mul] at hd
    have hda : eval t da ≠ 0 := fun h => hd (by rw [h,zero_mul])
    have hdb : eval t db ≠ 0 := fun h => hd (by rw [h,mul_zero])
    have he (l : B) : (Dₜ t).slope (.inl l) = D.slope (.inl l) := by
      change D.slope (.inl l) + t 0 * shift (.inl l) = _
      rw [hs₀,mul_zero,add_zero]
    have hb := hbRead t ht hdb i
    have eh : (Dₜ t).slope (.inr h) = D.slope (.inr h) + t 0 * shift (.inr h) := rfl
    simp only [M,d,map_mul,map_add,eval_X,eval_C,ha.2.2 t hda i,hb,L,he,eh]
    ring

#print axioms short_scaled_column1858
end RectangularH3.X2
