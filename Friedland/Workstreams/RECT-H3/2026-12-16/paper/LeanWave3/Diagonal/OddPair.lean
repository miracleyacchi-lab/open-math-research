import OddGlue
namespace RectangularH3.ShortJoint
noncomputable section
open scoped BigOperators
variable {b k : ℕ}
abbrev OC (b k : ℕ) := Fin b ⊕ SharedV k
def pairY (π : Equiv.Perm (Fin b)) : (Fin b ⊕ SharedLabel b k) → Fin b → ℂ
  | .inl h,j => if h = j then 1 else 0
  | .inr t,j => sharedY π t j
def pairZ : (Fin b ⊕ SharedLabel b k) → OC b k → ℂ
  | .inl h,.inl j => if h = j then 1 else 0
  | .inr t,.inr l => sharedZ t l
  | _,_ => 0

theorem pair_slot (π : Equiv.Perm (Fin b)) (hne : ∀ h, π h ≠ h) :
    LocalSpan (fun h e => graph e h) (pairY (k := k) π) pairZ := by
  classical
  intro T
  let F j l := T true j l - slope j * T false j l
  obtain ⟨f,hf⟩ := shared_surj π hne (fun j l => F j (.inr l))
  let u : Fin b ⊕ SharedLabel b k → Bool → ℂ :=
    Sum.elim (fun h e => if e then F h (.inl h) else 0) f
  let v : Fin b → Fin b → ℂ := fun h j => F j (.inl h) / (slope h - slope j)
  let A e j l := ∑ t, u t e * (pairY π t j * (pairZ t l : ℂ))
  let B e j (l : OC b k) := ∑ h : Fin b, graph e h * (v h j * (pairZ (.inl h) l : ℂ))
  let w : Fin b → OC b k → ℂ := fun j l => T false j l - A false j l - B false j l
  have H (j : Fin b) (l : OC b k) : F j l =
      (∑ t, (u t true - slope j * u t false) * (pairY π t j * pairZ t l)) +
      (∑ h : Fin b, (slope h - slope j) * (v h j * pairZ (.inl h) l)) := by
    rw [Fintype.sum_sum_type]
    cases l with
    | inl l =>
      simp only [pairZ, pairY, mul_zero, Finset.sum_const_zero,add_zero,
        mul_ite,mul_one,Fintype.sum_ite_eq',u,Sum.elim_inl,Bool.false_eq_true,↓reduceIte,sub_zero]
      by_cases h : l = j
      · subst l; simp [v]
      · simp [h,v,mul_div_cancel₀ _ (slope_ne h)]
    | inr l =>
      simpa [pairZ,pairY,u] using (hf j l).symm
  refine ⟨u,v,w,?_⟩
  intro e j l
  have corr : (∑ h : Fin b, graph e h * (pairY (k := k) π (.inl h) j * w h l)) =
      graph e j * w j l := by
    rw [Fintype.sum_eq_single j]
    · simp [pairY]
    · intro h hne; simp [pairY,hne]
  rw [Finset.sum_add_distrib,corr]
  change T e j l = A e j l + (B e j l + graph e j * w j l)
  cases e with
  | false =>
    simp only [graph,Bool.false_eq_true,↓reduceIte,one_mul,w]
    ring
  | true =>
    have proj : F j l =
        (A true j l - slope j * A false j l) + (B true j l - slope j * B false j l) := by
      rw [H]
      simp only [A,B,graph,Bool.false_eq_true,↓reduceIte,one_mul,Finset.mul_sum,
        sub_mul,mul_assoc,Finset.sum_sub_distrib]
    calc
      _ = F j l + slope j * T false j l := by dsimp [F]; ring
      _ = _ := by rw [proj]; simp only [graph,↓reduceIte,w]; ring
#print axioms pair_slot
end
end RectangularH3.ShortJoint
