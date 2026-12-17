import MixedContactStationary

/-! The literal full-column test for the coded second arms modulo
all pair radials. This does not assert a witness of full column rank. -/
namespace RectangularH3.FortyEight.Mixed
open scoped BigOperators
open Submodule
noncomputable section
variable {r a b c : ℕ}

abbrev FreeAxes (j0 : Fin r → Fin b) (t : Fin r) :=
  {j : Fin b // j ≠ j0 t}

abbrev AugIndex (j0 : Fin r → Fin b) :=
  (Fin c × Fin r) ⊕ (Σ t : Fin r, FreeAxes j0 t)

def basisSecond (j : Fin b) : Fin b → ℂ := Pi.single j 1

def augmentedColumn (z : Marks r a b c → ℂ) (j0 : Fin r → Fin b) :
    AugIndex (c := c) j0 → (Fin c → PairSpace a b)
  | .inl (k,t) => Pi.single k (radial (xAt z t) (yAt z t))
  | .inr ⟨t,j⟩ => fun k =>
      z (.inr (t,k)) • pureSecondMap z t (basisSecond j.val)

private theorem radial_is_mem (z : Marks r a b c → ℂ) (t : Fin r) :
    radial (xAt z t) (yAt z t) ∈ allRadials z :=
  subset_span (Set.mem_range_self t)

private theorem pure_y (z : Marks r a b c → ℂ) (t : Fin r) :
    pureSecondMap z t (yAt z t) = radial (xAt z t) (yAt z t) := by
  rfl

private theorem secondQuot_y (z : Marks r a b c → ℂ) (t : Fin r) :
    secondQuot z t (yAt z t) = 0 := by
  change (allRadials z).mkQ (pureSecondMap z t (yAt z t)) = 0
  rw [pure_y]
  exact LinearMap.mem_ker.mp (by rw [ker_mkQ]; exact radial_is_mem z t)

/-- Represent each actual arm by coordinates not including its pivot.
The omitted coordinate is removed using its true marked radial. -/
theorem represented_offPivot (z : Marks r a b c → ℂ)
    (j0 : Fin r → Fin b) (t : Fin r) (hy : yAt z t (j0 t) ≠ 0)
    (m : secondArm z t) :
    ∃ d : FreeAxes j0 t → ℂ,
      (m : PairSpace a b ⧸ allRadials z) =
        ∑ j, d j • secondQuot z t (basisSecond j.val) := by
  classical
  obtain ⟨v,hv⟩ := m.property
  let v' : Fin b → ℂ := v - (v (j0 t) / yAt z t (j0 t)) • yAt z t
  have hzero : v' (j0 t) = 0 := by
    change v (j0 t) - (v (j0 t) / yAt z t (j0 t)) * yAt z t (j0 t) = 0
    rw [div_mul_cancel₀ _ hy, sub_self]
  have hsame : secondQuot z t v' = m.val := by
    change secondQuot z t (v - (v (j0 t) / yAt z t (j0 t)) • yAt z t) = m.val
    simp only [map_sub, map_smul, secondQuot_y, smul_zero, sub_zero, hv]
  refine ⟨fun j => v' j.val, ?_⟩
  rw [← hsame]
  simp only [← map_smul, ← map_sum]
  congr 1
  ext j
  by_cases h : j = j0 t
  · subst j
    rw [hzero]
    symm
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [basisSecond, i.property]
  · have hi : (⟨j,h⟩ : FreeAxes j0 t) ∈ Finset.univ := Finset.mem_univ _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change v' j = ∑ i : FreeAxes j0 t, v' i.val * basisSecond i.val j
    rw [Finset.sum_eq_single_of_mem ⟨j,h⟩ hi]
    · simp [basisSecond]
    · intro i _ hi'
      have hne : i.val ≠ j := fun eq => hi' (Subtype.ext eq)
      simp [basisSecond, hne]

/-- Evaluation of a full augmented linear combination at one third slice. -/
theorem augmented_eval (z : Marks r a b c → ℂ) (j0 : Fin r → Fin b)
    (d : Fin c → Fin r → ℂ) (v : ∀ t, FreeAxes j0 t → ℂ) (k : Fin c) :
    (∑ i : AugIndex (c := c) j0,
       (Sum.elim (fun p : Fin c × Fin r => d p.1 p.2) (fun p => v p.1 p.2) i) •
         augmentedColumn z j0 i) k =
      (∑ t, d k t • radial (xAt z t) (yAt z t)) +
        ∑ t, z (.inr (t,k)) •
          ∑ j : FreeAxes j0 t, v t j • pureSecondMap z t (basisSecond j.val) := by
  classical
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma,
    Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, augmentedColumn]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne
      simp [hne]
    · simp
  · apply Finset.sum_congr rfl
    intro t _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The exact F1 link: no virtual columns and no independent auxiliary
quotient appear in the hypotheses. -/
theorem codedSecond_injective_of_augmented (z : Marks r a b c → ℂ)
    (j0 : Fin r → Fin b) (hy : ∀ t, yAt z t (j0 t) ≠ 0)
    (hlin : LinearIndependent ℂ (augmentedColumn z j0)) :
    Function.Injective (codedSecond z) := by
  classical
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  · intro m hm
    choose d hd using fun t => represented_offPivot z j0 t (hy t) (m t)
    let rep (k : Fin c) : PairSpace a b :=
      ∑ t, z (.inr (t,k)) •
        ∑ j : FreeAxes j0 t, d t j • pureSecondMap z t (basisSecond j.val)
    have hQ (k : Fin c) : (allRadials z).mkQ (rep k) = 0 := by
      have h := congrFun hm k
      change ∑ t, z (.inr (t,k)) • (m t).val = 0 at h
      simp only [rep, map_sum, map_smul]
      change ∑ t, z (.inr (t,k)) •
        ∑ j : FreeAxes j0 t, d t j • secondQuot z t (basisSecond j.val) = 0
      simpa only [← hd] using h
    have hrad (k : Fin c) : -(rep k) ∈ allRadials z := by
      have hh : rep k ∈ allRadials z := by
        have hh := LinearMap.mem_ker.mpr (hQ k)
        rwa [ker_mkQ] at hh
      exact (allRadials z).neg_mem hh
    choose R hR using fun k =>
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hrad k)
    let f : AugIndex (c := c) j0 → ℂ :=
      Sum.elim (fun p : Fin c × Fin r => R p.1 p.2) (fun p => d p.1 p.2)
    have hz : ∑ i, f i • augmentedColumn z j0 i = 0 := by
      funext k
      rw [augmented_eval z j0 R d, hR k]
      exact neg_add_cancel (rep k)
    have hzero := (Fintype.linearIndependent_iff.mp hlin) f hz
    funext t
    apply Subtype.ext
    rw [hd]
    apply Finset.sum_eq_zero
    intro j _
    have h := hzero (.inr ⟨t,j⟩)
    change d t j = 0 at h
    rw [h, zero_smul]

#print axioms represented_offPivot
#print axioms codedSecond_injective_of_augmented
end
end RectangularH3.FortyEight.Mixed
