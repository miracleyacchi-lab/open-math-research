import FourierCommon129

/-! Block injection takes place in the one physical quotient of all
R radial products. There is no "local radius" or post-hoc quotient
identification. -/
namespace RectangularH3.FortyEight.Mixed.Fourier129
open MvPolynomial
noncomputable section
variable {r a b c : ℕ} {ι : Type*} [DecidableEq ι]
variable (owner : Fin r → ι) (slice : Fin c → ι)

abbrev Labels (s : ι) := {t : Fin r // owner t = s}
abbrev Slices (s : ι) := {k : Fin c // slice k = s}

def batchSecond (z : Raw r a b c) (s : ι)
    (v : (t : Labels owner s) → secondArm z t.val) :
    Slices slice s → PairSpace a b ⧸ allRadials z :=
  fun k => ∑ t : Labels owner s, z (.inr (t.val,k.val)) • (v t).val

theorem batch_on_slice (z : Raw r a b c)
    (hoff : ∀ i k, owner i ≠ slice k → z (.inr (i,k)) = 0)
    (s : ι) (v : (t : Fin r) → secondArm z t) (k : Slices slice s) :
    batchSecond owner slice z s (fun t => v t.val) k = codedSecond z v k.val := by
  classical
  change (∑ t : Labels owner s, z (.inr (t.val,k.val)) • (v t.val).val) =
    ∑ t : Fin r, z (.inr (t,k.val)) • (v t).val
  calc
    _ = ∑ t ∈ (Finset.univ.filter (fun t : Fin r => owner t = s)),
        z (.inr (t,k.val)) • (v t).val :=
      (Finset.sum_subtype (p := fun t : Fin r => owner t = s) _
        (fun t => by simp) (fun t => z (.inr (t,k.val)) • (v t).val)).symm
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases ht : owner t = s
      · simp [ht]
      · have htk : owner t ≠ slice k.val := fun hh => ht (hh.trans k.property)
        simp [ht,hoff t k.val htk]

theorem codedSecond_of_disjoint_batches (z : Raw r a b c)
    (hoff : ∀ i k, owner i ≠ slice k → z (.inr (i,k)) = 0)
    (h : ∀ s, Function.Injective (batchSecond owner slice z s)) :
    Function.Injective (codedSecond z) := by
  intro u v he
  funext t
  let s := owner t
  have hs : batchSecond owner slice z s (fun j => u j.val) =
      batchSecond owner slice z s (fun j => v j.val) := by
    funext k
    rw [batch_on_slice owner slice z hoff, batch_on_slice owner slice z hoff]
    exact congrFun he k.val
  exact congrFun (h s hs) ⟨t,rfl⟩

/-- The exact gluing connector, conditional only on the geometric
interpretation of each single-batch minor and a witness for it. The
result is principal on the common *raw variables* but the conclusion's
marked configuration after applying the support restriction. -/
theorem principal_coded_supported [Fintype ι]
    (p : ι → Poly r a b c)
    (h : ∀ s, ∃ z, eval (supported owner slice z) (p s) ≠ 0)
    (interpret : ∀ s (z : Raw r a b c), eval (supported owner slice z) (p s) ≠ 0 →
      Function.Injective (batchSecond owner slice (supported owner slice z) s)) :
    Principal (fun z : Raw r a b c => Function.Injective (codedSecond (supported owner slice z))) := by
  apply (simultaneous_supported_minors owner slice p h).mono
  intro z hn
  exact codedSecond_of_disjoint_batches owner slice (supported owner slice z)
    (supported_off owner slice z) (fun s => interpret s z (hn s))

/-- Actual full r-label coded injection, not only compatibility of
abstract quotient planes or injectivity of any one batch. -/
theorem exists_actual_codedSecond [Fintype ι]
    (p : ι → Poly r a b c)
    (h : ∀ s, ∃ z, eval (supported owner slice z) (p s) ≠ 0)
    (interpret : ∀ s (z : Raw r a b c), eval (supported owner slice z) (p s) ≠ 0 →
      Function.Injective (batchSecond owner slice (supported owner slice z) s)) :
    ∃ z : Raw r a b c, Function.Injective (codedSecond z) := by
  obtain ⟨z, hz⟩ := (principal_coded_supported owner slice p h interpret).nonempty
  exact ⟨supported owner slice z, hz⟩

#print axioms batch_on_slice
#print axioms codedSecond_of_disjoint_batches
#print axioms principal_coded_supported
#print axioms exists_actual_codedSecond
end
end RectangularH3.FortyEight.Mixed.Fourier129
