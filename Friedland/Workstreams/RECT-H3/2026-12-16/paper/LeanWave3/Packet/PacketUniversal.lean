import PacketPlain

/-!
# One common middle chart for every actual plain-core row

The projection F is reconstructed from the receiver's labels. Spark on
the raw middle list implies every required complementary minor, including
all choices of donors, omissions, and center orders simultaneously.
-/
namespace RectangularH3.Packet

open Matrix

noncomputable section

variable {a b c m r s D : ℕ}

theorem stack_spark (U : Matrix (Fin s) (Fin b) ℂ)
    (Y : Matrix (Fin m) (Fin b) ℂ)
    (j₀ : Fin (b-s) ↪ Fin m)
    (h : ∀ j : Fin (b-s) ↪ Fin m, Function.Surjective
      (stackRows U (Y.submatrix j id)).mulVec) :
    ∃ F : Matrix (Fin b) (Fin (b-s)) ℂ, QuotientSplit U F ∧ Spark (Y * F) := by
  have hu : Function.Surjective U.mulVec := by
    intro v
    obtain ⟨w,hw⟩ := h j₀ (Sum.elim v 0)
    rw [stackRows_mulVec] at hw
    exact ⟨w,funext fun i => congrFun hw (.inl i)⟩
  obtain ⟨F,hf⟩ := quotient_split U hu
  obtain ⟨T,L,hL⟩ := hf.split
  refine ⟨F,hf,fun j => Matrix.mulVec_surjective_iff_isUnit.mp ?_⟩
  intro v
  obtain ⟨w,hw⟩ := h j (Sum.elim 0 v)
  rw [stackRows_mulVec] at hw
  have h₁ : U.mulVec w = 0 := funext fun i => congrFun hw (.inl i)
  have h₂ : (Y.submatrix j id).mulVec w = v := funext fun i => congrFun hw (.inr i)
  have he := congrArg (fun A : Matrix (Fin b) (Fin b) ℂ => A.mulVec w) hL
  change (T * U + F * L).mulVec w = (1 : Matrix (Fin b) (Fin b) ℂ).mulVec w at he
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,h₁,mulVec_zero,zero_add,one_mulVec,
    ← Matrix.mulVec_mulVec] at he
  refine ⟨L.mulVec w,?_⟩
  change ((Y.submatrix j id) * F).mulVec (L.mulVec w) = v
  rw [← Matrix.mulVec_mulVec,he,h₂]

theorem common_quotient (y : ListOf r b) (hy : Spark (Matrix.of y))
    (u : Fin s → Fin r) (j : Fin m → Fin r)
    (hs : s ≤ b) (hj : Function.Injective (Sum.elim u j))
    (e : Fin (b-s) ⊕ Fin D ≃ Fin m) :
    ∃ F : Matrix (Fin b) (Fin (b-s)) ℂ, QuotientSplit (labels y u) F ∧
      Spark (labels y j * F) := by
  apply stack_spark _ _ (inPart e)
  intro σ
  let K := Fin s ⊕ Fin (b-s)
  let l : K → Fin r := Sum.elim u (j ∘ σ)
  have hl : Function.Injective l := by
    intro i k hik
    cases i with
    | inl i =>
      cases k with
      | inl k => exact congrArg Sum.inl (Sum.inl.inj (hj (a₁ := .inl i) (a₂ := .inl k) hik))
      | inr k => exact (Sum.inl_ne_inr (hj (a₁ := .inl i) (a₂ := .inr (σ k)) hik)).elim
    | inr i =>
      cases k with
      | inl k => exact (Sum.inr_ne_inl (hj (a₁ := .inr (σ i)) (a₂ := .inl k) hik)).elim
      | inr k => exact congrArg Sum.inr (σ.injective (Sum.inr.inj (hj (a₁ := .inr (σ i)) (a₂ := .inr (σ k)) hik)))
  let g : K ≃ Fin b := Fintype.equivFinOfCardEq (by simp [K]; omega)
  let z : Fin b ↪ Fin r := ⟨l ∘ g.symm,hl.comp g.symm.injective⟩
  intro v
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (hy z) (v ∘ g.symm)
  refine ⟨w,?_⟩
  funext i
  have hw' := congrFun hw (g i)
  change (∑ t, y (l (g.symm (g i))) t * w t) = v (g.symm (g i)) at hw'
  rw [g.symm_apply_apply] at hw'
  cases i <;> exact hw'

variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → ℕ) (E : ListOf r a)

/-- All non-numerical conditions have reduced to a single raw Spark
condition on the middle lists, with no exceptional choice of quotient. -/
theorem universal_core (hh : Function.Injective h) (hy : Spark (Matrix.of y)) (i : Fin r)
    (j : Fin m → Fin r) (u : Fin s → Fin r)
    (hs : s ≤ b) (hj : Function.Injective (Sum.elim u j))
    (ho : ∀ l, x (j l) = x i) (hf : ∀ l, f (j l) = f i)
    (hu : ∀ l, x (u l) = f i)
    (e : Fin (b-s) ⊕ Fin D ≃ Fin m)
    (t : Fin D) (ht : j (outPart e t) ≠ i)
    (hd : d (j (outPart e t)) = d i)
    (hsel : ∀ l, j l ≠ i → d (j l) = d i → h (j l) ≤ h (j (outPart e t)) →
      ∃ t', outPart e t' = l) :
    output y z h E i (j (outPart e t)) ∈ coreSpace x y z f d h E := by
  obtain ⟨F,hq,hm⟩ := common_quotient y hy u j hs hj e
  exact plain_core x y z f d h E hh i j u ho hf hu F hq hm e t ht hd hsel

end

#print axioms common_quotient
#print axioms universal_core

end RectangularH3.Packet
