import PolesHitGuardExplicit

namespace RectangularH3.FiveCorePoles
variable {K : Type*} [Field K]

/-- One source denominator per (source,plane,column), not one per target.
Every prescribed hit uses this very array; uniqueness is the original
coordinate roster theorem. -/
theorem poles_source_denominators {n m : ℕ} (hm : m≤n+1)
    (b : Fin n → Fin 3 → Fin 2 → K)
    (c a : Fin n → Fin m → Fin 3 → Fin 2 → K)
    (hb : ∀ u t i, b u t i ≠ 0)
    (hc : ∀ u v t i, polesHit n m u.val v.val t → c u v t i ≠ 0)
    (ha : ∀ u v t i, polesHit n m u.val v.val t → a u v t i ≠ b u t i) :
    ∃ d : Fin n → Fin 3 → Fin 2 → K,
       (∀ u t i, d u t i ≠ 0) ∧
       ∀ u v t i, polesHit n m u.val v.val t →
         b u t i * (1 + c u v t i / d u t i) = a u v t i := by
  classical
  let d (u : Fin n) (t : Fin 3) (i : Fin 2) : K :=
    if h : ∃ v : Fin m, polesHit n m u.val v.val t then
      c u h.choose t i * b u t i / (a u h.choose t i - b u t i)
    else 1
  refine ⟨d,?_,?_⟩
  · intro u t i
    unfold d
    split
    · rename_i h
      exact div_ne_zero (mul_ne_zero (hc u h.choose t i h.choose_spec) (hb u t i))
        (sub_ne_zero.mpr (ha u h.choose t i h.choose_spec))
    · exact one_ne_zero
  · intro u v t i hit
    have h : ∃ w : Fin m, polesHit n m u.val w.val t := ⟨v,hit⟩
    have he : h.choose = v := Fin.ext
      (poles_original_hit_unique_target u.isLt h.choose.isLt v.isLt hm h.choose_spec hit)
    have hn := sub_ne_zero.mpr (ha u v t i hit)
    simp only [d,dif_pos h,he]
    field_simp [hb u t i,hc u v t i hit,hn]
    ring

/-- A single nonzero scale avoids all the literal affine holes,
including the additional nonparallelism exclusions if supplied. -/
theorem poles_choose_common_scale [Infinite K] {I : Type*} [Fintype I]
    (s b : I → K) (hs : ∀ i, s i ≠ 0) :
    ∃ η : K, η ≠ 0 ∧ ∀ i, η * s i ≠ b i := by
  classical
  let holes : Finset K := insert 0 (Finset.univ.image fun i => b i / s i)
  obtain ⟨η,hη⟩ := Infinite.exists_notMem_finset holes
  refine ⟨η,?_,?_⟩
  · intro he
    subst η
    exact hη (Finset.mem_insert_self _ _)
  · intro i he
    have he' : η = b i / s i := (eq_div_iff (hs i)).mpr he
    exact hη (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he'.symm⟩))

#print axioms poles_choose_common_scale
#print axioms poles_source_denominators
end RectangularH3.FiveCorePoles
