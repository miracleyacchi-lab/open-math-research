import ActualContactDefectProfile143

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

/-- Finite conormal-fibre tests can each be witnessed at a different
maximal-rank incidence point. They then coexist at one actual free
mark configuration and are transported by one invariant section. -/
theorem actualConormalTests144 {I : Type*} [Fintype I]
    (f : I → MvPolynomial (Marks r a b c ⊕ TensorIndex a b c) ℂ)
    (hf : ∀ i, ∃ (z : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ),
      (∀ x, Gale.rankC ((rawJac r a b c).map (eval x)) ≤
        Gale.rankC ((rawJac r a b c).map (eval z))) ∧
        IsConormal133 z v ∧ eval (Sum.elim z v) (f i) ≠ 0) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∃ v : TensorIndex a b c → ℂ,
        IsConormal133 z v ∧ ∀ i, eval (Sum.elim z v) (f i) ≠ 0) := by
  classical
  choose z v hmax hv hf' using hf
  let M := (rawJac r a b c)ᵀ
  have hmax' (i : I) (x : Marks r a b c → ℂ) :
      Gale.rankC (M.map (eval x)) ≤ Gale.rankC (M.map (eval (z i))) := by
    change ((rawJac r a b c).map (eval x))ᵀ.rank ≤
      ((rawJac r a b c).map (eval (z i)))ᵀ.rank
    rw [Matrix.rank_transpose,Matrix.rank_transpose]
    exact hmax i x
  choose W hW hgen using (fun i => section_at_max28 M (z i) (hmax' i) (v i) (hv i))
  have hK (i : I) (x : Marks r a b c → ℂ) : IsConormal133 x (eval x ∘ W i) :=
    kernel_eval M (W i) (kernel_identity28 M (W i) (hgen i)) x
  have htest (i : I) : Contact.Generic (fun x : Marks r a b c → ℂ =>
        eval (Sum.elim x (eval x ∘ W i)) (f i) ≠ 0) := by
    let p := bind₁ (Sum.elim X (W i)) (f i)
    have hEq (x : Marks r a b c → ℂ) :
        eval x p = eval (Sum.elim x (eval x ∘ W i)) (f i) := evaluate_graph28 (W i) x (f i)
    refine ⟨p,?_ ,fun x hx => by simpa only [← hEq x] using hx⟩
    intro hp
    apply hf' i
    rw [← hW i,← hEq,hp,map_zero]
  apply (Contact.generic_forall htest).mono
  intro x hx
  let U (i : I) := eval x ∘ W i
  let g (i : I) : MvPolynomial I ℂ :=
    bind₁ (Sum.elim (fun q => C (x q))
      (fun q => ∑ l : I, X l * C (U l q))) (f i)
  have hEq (i : I) (e : I → ℂ) :
      eval e (g i) = eval (Sum.elim x (∑ l : I, e l • U l)) (f i) := by
    dsimp only [g]
    rw [show eval e (bind₁ _ (f i)) = eval (fun q => eval e ((Sum.elim (fun q => C (x q))
      (fun q => ∑ l : I, X l * C (U l q))) q)) (f i) from aeval_bind₁ e _ _]
    apply congrArg (fun t => eval t (f i))
    funext q
    cases q with
    | inl q => exact eval_C _
    | inr q => simp [map_sum,Finset.sum_apply]
  have hg (i : I) : g i ≠ 0 := by
    intro he
    let d : I → ℂ := Pi.single i 1
    have h := hEq i d
    rw [he,map_zero] at h
    have hsum : (∑ l : I, d l • U l) = U i := by
      rw [Finset.sum_eq_single i]
      · simp [d]
      · intro l hl hne
        simp [d,Pi.single_eq_of_ne hne]
      · simp
    rw [hsum] at h
    exact hx i h.symm
  have hG : Contact.Generic (fun e : I → ℂ => ∀ i, eval e (g i) ≠ 0) :=
    Contact.generic_forall (fun i => ⟨g i,hg i,fun _ h => h⟩)
  obtain ⟨e,he⟩ := hG.nonempty
  refine ⟨∑ l : I, e l • U l,?_,fun i => by simpa only [← hEq i e] using he i⟩
  change (M.map (eval x)).mulVecLin _ = 0
  apply LinearMap.mem_ker.mp
  exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr (hK l x)))

/-- Mark-wise generic local witnesses give one invariant conormal carrying
the same tests, jointly with a prescribed nonzero conormal witness. -/
theorem invariantConormalTests144 (h : Strict a b c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (n : ℕ)
    (f : Fin n → MvPolynomial (Marks (expected a b c) a b c ⊕ TensorIndex a b c) ℂ)
    (hf : ∀ i, ∃ (z : Marks (expected a b c) a b c → ℂ) (v : TensorIndex a b c → ℂ),
      (∀ x, Gale.rankC ((rawJac (expected a b c) a b c).map (eval x)) ≤
        Gale.rankC ((rawJac (expected a b c) a b c).map (eval z))) ∧
        IsConormal133 z v ∧ eval (Sum.elim z v) (f i) ≠ 0) :
    ∃ T : ConormalWord133 (expected a b c) a b c,
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => (eval z ∘ T) ≠ 0 ∧
        ∀ i, eval (Sum.elim z (eval z ∘ T)) (f i) ≠ 0) := by
  classical
  let R := expected a b c
  have hmax := max_rank28 (rawJac R a b c)
  obtain ⟨z,hz⟩ := hmax.nonempty
  obtain ⟨v,hv,hne⟩ := nonzero_conormal133 z (raw_rank_defect_of_no_grid132 hfail z)
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hne
  let F : Fin n ⊕ Unit → MvPolynomial (Marks R a b c ⊕ TensorIndex a b c) ℂ :=
    Sum.elim f (fun _ => X (.inr q))
  have hF (i : Fin n ⊕ Unit) : ∃ (z : Marks R a b c → ℂ) (v : TensorIndex a b c → ℂ),
      (∀ x, Gale.rankC ((rawJac R a b c).map (eval x)) ≤
        Gale.rankC ((rawJac R a b c).map (eval z))) ∧
        IsConormal133 z v ∧ eval (Sum.elim z v) (F i) ≠ 0 := by
    cases i with
    | inl i => exact hf i
    | inr i => exact ⟨z,v,hz,hv,by simpa [F] using hq⟩
  have hG := actualConormalTests144 F hF
  have hr := actual_radial_open132 (c := c) (strict_radial_room132 h)
  obtain ⟨x,⟨⟨hx,hm⟩,u,hu,hFu⟩⟩ := ((hr.and hmax).and hG).nonempty
  have hu' : u ≠ 0 := by
    intro he
    have hb := hFu (.inr ())
    simp [F,he] at hb
  obtain ⟨T,_,hT,hK,hcert⟩ := triple_conormal x hx hm u hu hu'
  refine ⟨T,hT,(fun y => kernel_eval _ _ hK y),?_⟩
  exact hcert n f (fun i => hFu (.inl i))

#print axioms actualConormalTests144
#print axioms invariantConormalTests144
end
end RectangularH3.FortyEight.Mixed
