import MovingJets28

/-! Literal addition Jacobian in all three independent marked factors.
    The columns use the same pack order as the bounded-grid bridge;
    the base variables are grouped as pair marks plus third marks. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

abbrev TripleMarks28 (r a b c : ℕ) := Marks25 r a b ⊕ (Fin r × Fin c)
abbrev Vel28 (r a b c : ℕ) := Fin r × (Fin a ⊕ Fin b ⊕ Fin c)

def jac28 (r a b c : ℕ) :
    Matrix (Fin a × Fin b × Fin c) (Vel28 r a b c)
      (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  fun (i,j,k) (t,s) => match s with
  | .inl v => if v=i then X (.inl (t,.inr j)) * X (.inr (t,k)) else 0
  | .inr (.inl v) => if v=j then X (.inl (t,.inl i)) * X (.inr (t,k)) else 0
  | .inr (.inr v) => if v=k then X (.inl (t,.inl i)) * X (.inl (t,.inr j)) else 0

def jacKernel28 (z : TripleMarks28 r a b c → ℂ) :=
  LinearMap.ker ((jac28 r a b c).map (eval z)).mulVecLin

theorem jac_action28 (z : TripleMarks28 r a b c → ℂ) (q : Vel28 r a b c → ℂ)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    ((jac28 r a b c).map (eval z)).mulVec q (i,j,k) = ∑ t : Fin r,
      (q (t,.inl i) * (z (.inl (t,.inr j)) * z (.inr (t,k))) +
      z (.inl (t,.inl i)) * (q (t,.inr (.inl j)) * z (.inr (t,k))) +
      z (.inl (t,.inl i)) * (z (.inl (t,.inr j)) * q (t,.inr (.inr k)))) := by
  change (∑ s : Vel28 r a b c, eval z (jac28 r a b c (i,j,k) s)*q s) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [jac28,apply_ite,ite_mul,Finset.sum_ite_eq']
  ring

theorem actual_surjective28 :
    ComplexSpan a b c r ↔ ∃ z : TripleMarks28 r a b c → ℂ,
      Function.Surjective ((jac28 r a b c).map (eval z)).mulVec := by
  constructor
  · rintro ⟨x,y,z,h⟩
    let p : TripleMarks28 r a b c → ℂ :=
      Sum.elim (fun (t,s) => s.elim (x t) (y t)) (fun (t,k) => z t k)
    refine ⟨p,?_⟩
    intro T
    obtain ⟨u,v,w,hu⟩ := h fun i j k => T (i,j,k)
    refine ⟨fun (t,s) => s.elim (u t) (Sum.elim (v t) (w t)),?_⟩
    funext ⟨i,j,k⟩
    rw [jac_action28]
    exact (hu i j k).symm
  · rintro ⟨p,h⟩
    refine ⟨fun t i => p (.inl (t,.inl i)),fun t j => p (.inl (t,.inr j)),
      fun t k => p (.inr (t,k)),?_⟩
    intro T
    obtain ⟨q,hq⟩ := h fun (i,j,k) => T i j k
    refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),
      fun t k => q (t,.inr (.inr k)),?_⟩
    intro i j k
    exact (congrFun hq (i,j,k)).symm.trans (jac_action28 _ _ _ _ _)

def moveTriples28 (a b c : ℕ) (τ : Equiv.Perm (Fin r)) :
    Equiv.Perm (TripleMarks28 r a b c) :=
  Equiv.sumCongr (Equiv.prodCongr τ (Equiv.refl _)) (Equiv.prodCongr τ (Equiv.refl _))

def moveVel28 (a b c : ℕ) (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Vel28 r a b c) :=
  Equiv.prodCongr τ (Equiv.refl _)

theorem move_jac28 (z : TripleMarks28 r a b c → ℂ)
    (τ : Equiv.Perm (Fin r)) (u : Vel28 r a b c → ℂ)
    (hu : u ∈ jacKernel28 (z ∘ moveTriples28 a b c τ)) :
    u ∘ moveVel28 a b c τ.symm ∈ jacKernel28 z := by
  apply LinearMap.mem_ker.mpr
  funext ⟨i,j,k⟩
  have h := congrFun (show ((jac28 r a b c).map (eval (z ∘ moveTriples28 a b c τ))).mulVec u = 0
      from LinearMap.mem_ker.mp hu) (i,j,k)
  rw [jac_action28] at h
  change ((jac28 r a b c).map (eval z)).mulVec _ (i,j,k) = _
  rw [jac_action28,← Equiv.sum_comp τ]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro t _
  simp [moveTriples28,moveVel28]

#print axioms jac_action28
#print axioms actual_surjective28
#print axioms move_jac28
end
end RectangularH3.FortyEight
