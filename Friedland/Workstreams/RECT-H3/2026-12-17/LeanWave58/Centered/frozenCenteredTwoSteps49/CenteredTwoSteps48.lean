import PacketQuotient

/-! Proof components for CENTERED and SPLIT_LADDER §§2,4.
The donor arrays are tested in one fixed receiving quotient. The
second full-map quotient is really constructed from the first donor. -/
namespace RectangularH3.Centered

open Matrix
noncomputable section

/-- A receiving column array containing the identity gives a sparse
right inverse without constructing or inverting an ambient matrix. -/
theorem onto_of_pick {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix I J ℂ) (pick : I → J)
    (h : ∀ i j, M i (pick j) = (1 : Matrix I I ℂ) i j) :
    Function.Surjective M.mulVec := by
  classical
  intro y
  refine ⟨∑ j, y j • Pi.single (pick j) (1 : ℂ), ?_⟩
  rw [Matrix.mulVec_sum]
  funext i
  simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply, h]
  calc
    _ = (1 : Matrix I I ℂ).mulVec y i := by
      simp only [Matrix.mulVec_apply_eq_sum, mul_comm]
    _ = y i := congrFun (Matrix.one_mulVec y) i

def coordinateRows {p m : ℕ} (P : Fin p → Fin m) :
    Matrix (Fin p) (Fin m) ℂ :=
  Matrix.of fun i => Pi.single (P i) 1

/-- Core evaluations retain distinct selected coordinate rows. -/
theorem core_rows {p m : ℕ} (P : Fin p ↪ Fin m) :
    Function.Surjective (coordinateRows P).mulVec := by
  apply onto_of_pick _ P
  intro i j
  by_cases h : i=j
  · subst j
    simp [coordinateRows]
  have hn : P j ≠ P i := fun e => h (P.injective e.symm)
  simp [coordinateRows, h, hn]

/-- Tail combinations use actual full-map kernel vectors. Restrict
them to the core after selecting the basis. The selected core columns
form an identity on the combination rows and are disjoint from the
ordinary and pure tail rows. Every prescribed earlier-tail kernel
coordinate is zero before restriction as well. -/
theorem tail_rows {p h r d m k : ℕ}
    (F : Matrix (Fin m) (Fin k) ℂ) (hF : Packet.Spark F)
    (e : Fin k ⊕ Fin d ≃ Fin m)
    (P : Fin p ↪ Fin m) (J : Fin h ↪ Fin d) (prior : Fin r → Fin d)
    (core : Fin m → Prop) [DecidablePred core]
    (hP : ∀ i, ¬ core (P i))
    (hJ : ∀ j, core (Packet.outPart e (J j)))
    (hprior : ∀ j, ¬ core (Packet.outPart e (prior j))) :
    ∃ u : Fin h → Fin m → ℂ,
      (∀ i, vecMul (u i) F = 0) ∧
      (∀ i j, u i (Packet.outPart e (prior j)) = 0) ∧
      Function.Surjective
        (Packet.stackRows (coordinateRows P)
          (Matrix.of fun i j => if core j then u i j else 0)).mulVec := by
  classical
  choose u hu using fun i : Fin h =>
    (Packet.kernel_assignment F hF e (Pi.single (J i) 1)).exists
  have prior_zero (i : Fin h) (j : Fin r) : u i (Packet.outPart e (prior j)) = 0 := by
    have ne : prior j ≠ J i := by
      intro v
      apply hprior j
      rw [v]
      exact hJ i
    simpa only [Function.comp_apply, Pi.single_eq_of_ne ne] using congrFun (hu i).2 (prior j)
  refine ⟨u,fun i => (hu i).1,prior_zero,?_⟩
  let pick : Fin p ⊕ Fin h → Fin m := Sum.elim P (Packet.outPart e ∘ J)
  have hvalue (i : Fin h) (j : Fin d) :
      u i (Packet.outPart e j) = coordinateRows J i j := congrFun (hu i).2 j
  apply onto_of_pick _ pick
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · change coordinateRows P i (P j) = _
    by_cases hij : i=j
    · subst j
      simp [coordinateRows]
    have hn : P j ≠ P i := fun v => hij (P.injective v.symm)
    simp [coordinateRows, hij, hn]
  · have hn : Packet.outPart e (J j) ≠ P i := fun v => hP i (v ▸ hJ j)
    change coordinateRows P i (Packet.outPart e (J j)) = _
    simp [coordinateRows, hn]
  · change (if core (P j) then u i (P j) else 0) = _
    simp [hP j]
  change (if core (Packet.outPart e (J j)) then u i (Packet.outPart e (J j)) else 0) = _
  rw [if_pos (hJ j), hvalue]
  by_cases hij : i=j
  · subst j
    simp [coordinateRows]
  have hn : J j ≠ J i := fun v => hij (J.injective v.symm)
  simp [coordinateRows, hij, hn]


/-- Flatten exactly one sum of slot-row indices; no row is discarded. -/
def joined {p n k : ℕ} (B : Matrix (Fin p) (Fin k) ℂ)
    (A : Matrix (Fin n) (Fin k) ℂ) : Matrix (Fin (p+n)) (Fin k) ℂ :=
  (Packet.stackRows B A).submatrix finSumFinEquiv.symm id

theorem joined_onto {p n k : ℕ} (B : Matrix (Fin p) (Fin k) ℂ)
    (A : Matrix (Fin n) (Fin k) ℂ)
    (h : Function.Surjective (Packet.stackRows B A).mulVec) :
    Function.Surjective (joined B A).mulVec := by
  intro v
  obtain ⟨x,hx⟩ := h (v ∘ finSumFinEquiv)
  refine ⟨x,funext fun i => ?_⟩
  simpa only [joined, Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply, id_eq,
    Function.comp_apply, Equiv.apply_symm_apply] using congrFun hx (finSumFinEquiv.symm i)

/-- Two consecutive applications of the proven reverse step. Q is
one receiving quotient for every slot. F₂ is built from the chosen Y,
not specified independently. B contains any already occupied rows. -/
theorem two_steps {ι : Type*} [Fintype ι] {p n t : ι → ℕ}
    {b k s m v : ℕ} (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ)
    (A : Matrix (Fin m) (Fin (b-s)) ℂ → ∀ i, Matrix (Fin (n i)) (Fin m) ℂ)
    (D : Matrix (Fin v) (Fin (b-m)) ℂ → ∀ i, Matrix (Fin (t i)) (Fin v) ℂ)
    (hb : ∀ i, Function.Surjective (B i).mulVec)
    (ha : ∀ W, Packet.Spark W → ∀ i, Function.Surjective (A W i).mulVec)
    (hd : ∀ W, Packet.Spark W → ∀ i, Function.Surjective (D W i).mulVec)
    (cap : ∀ i, p i + n i + t i ≤ k)
    (hm : m ≤ b) (hv : v ≤ b) (hs : k ≤ s) (hn : k ≤ m)
    (hU : Function.Surjective U.mulVec) (hQ : Packet.farRank (U*Q)) :
    ∃ (F₁ : Matrix (Fin b) (Fin (b-s)) ℂ) (Y : Matrix (Fin m) (Fin b) ℂ)
      (F₂ : Matrix (Fin b) (Fin (b-m)) ℂ) (Z : Matrix (Fin v) (Fin b) ℂ),
      Packet.QuotientSplit U F₁ ∧ Packet.QuotientSplit Y F₂ ∧
      Packet.Spark (Y*F₁) ∧ Packet.Spark (Z*F₂) ∧
      Function.Surjective Y.mulVec ∧ Function.Surjective Z.mulVec ∧
      Packet.farRank (Z*Q) ∧
      ∀ i, Function.Surjective
        (Packet.stackRows (joined (B i) (A (Y*F₁) i*(Y*Q)))
          (D (Z*F₂) i*(Z*Q))).mulVec := by
  obtain ⟨F₁,Y,hF₁,hY₁,hY,hYQ,h₁⟩ :=
    Packet.active_step B A hb ha
      (fun i => le_trans (Nat.le_add_right _ _) (cap i)) hm U Q hU hQ hs
  let B' := fun i => joined (B i) (A (Y*F₁) i*(Y*Q))
  have hB' (i : ι) : Function.Surjective (B' i).mulVec := joined_onto _ _ (h₁ i)
  obtain ⟨F₂,Z,hF₂,hZ₂,hZ,hZQ,h₂⟩ :=
    Packet.active_step B' D hB' hd cap hv Y Q hY hYQ hn
  exact ⟨F₁,Y,F₂,Z,hF₁,hF₂,hY₁,hZ₂,hY,hZ,hZQ,h₂⟩

#print axioms onto_of_pick
#print axioms core_rows
#print axioms tail_rows
#print axioms joined_onto
#print axioms two_steps

end
end RectangularH3.Centered
