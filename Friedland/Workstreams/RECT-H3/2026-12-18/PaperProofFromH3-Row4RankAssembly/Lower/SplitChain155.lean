import SplitActualStep155

namespace RectangularH3.SmallWide.SplitReverse153
open Matrix Module Submodule
noncomputable section

/-- Run the reverse owner updates in their prescribed order, with different
owner widths and coefficient ranks at each step.  The one mark family
returned contains the original stopping owner and all fixed successors.
Each state's row space is exactly the old space plus the new actual rows. -/
theorem reverse_owner_chain
    {F M K G : Type*} [Field F] [Infinite F] [Fintype M] [Fintype K] [Fintype G]
    {I T : ℕ → Type*} [∀ i,Fintype (I i)] [∀ i,Fintype (T i)]
    {J : ℕ → G → Type*} [∀ i g,Fintype (J i g)]
    (B : Matrix K M F) (H₀ : Matrix M (I 0) F)
    (hb0 : Function.Injective H₀.mulVec) (hp0 : Function.Surjective (B*H₀).mulVec)
    (S₀ : G → Submodule F (K→F))
    (P : ∀ i,Matrix (T i) (I (i+1)) F) (hP : ∀ i,Function.Surjective (P i).mulVec)
    (hambient : ∀ i,Fintype.card (I (i+1))≤Fintype.card M)
    (onto : ∀ i,Matrix K (I (i+1)) F) (honto : ∀ i,Function.Surjective (onto i).mulVec)
    (C : ∀ i g,Matrix (I (i+1)) (J i g) F) (hC : ∀ i g,Function.Injective (C i g).mulVec)
    (quotient : ∀ i (H : Matrix M (I i) F), Function.Injective H.mulVec →
      ∃ A : Matrix (T i) M F, Function.Surjective A.mulVec ∧ A*H=0)
    (n : ℕ)
    (cap : ∀ i<n,∀ g,(finrank F (S₀ g)+∑ j ∈ Finset.range (i+1), Fintype.card (J j g))≤Fintype.card K) :
    ∃ Y : ∀ i,Matrix M (I i) F, ∃ S : ℕ → G → Submodule F (K→F),
      Y 0=H₀ ∧ S 0=S₀ ∧
      (∀ i≤n, Function.Injective (Y i).mulVec ∧ Function.Surjective (B*Y i).mulVec) ∧
      (∀ i<n, ∃ A : Matrix (T i) M F, Function.Surjective A.mulVec ∧ A*Y i=0 ∧ A*Y (i+1)=P i) ∧
      (∀ i<n,∀ g,S (i+1) g=S i g ⊔ ((B*Y (i+1))*C i g).mulVecLin.range) ∧
      ∀ i≤n,∀ g, finrank F (S i g)=finrank F (S₀ g)+∑ j ∈ Finset.range i,Fintype.card (J j g) := by
  classical
  induction n with
  | zero =>
    let Y : ∀ i,Matrix M (I i) F := Function.update (fun i => (0 : Matrix M (I i) F)) 0 H₀
    refine ⟨Y,fun _ => S₀,by simp [Y],rfl,?_,?_,?_,?_⟩
    · intro i hi
      have : i=0 := by omega
      subst i
      simpa [Y] using And.intro hb0 hp0
    · intro i hi
      exact (Nat.not_lt_zero _ hi).elim
    · intro i hi
      exact (Nat.not_lt_zero _ hi).elim
    · intro i hi g
      have : i=0 := by omega
      simp [this]
  | succ n ih =>
    obtain ⟨Y,S,hY0,hS0,hY,hQ,hS,hF⟩ := ih (fun i hi => cap i (by omega))
    obtain ⟨A,hA,hAH⟩ := quotient n (Y n) (hY n le_rfl).1
    have hcap (g : G) : finrank F (S n g)+Fintype.card (J n g)≤Fintype.card K := by
      have hh := cap n (by omega) g
      rw [Finset.sum_range_succ] at hh
      rw [hF n le_rfl g,add_assoc]
      exact hh
    obtain ⟨Z,hAZ,hZ,hBZ,hF'⟩ := actual_reverse_step A B (Y n) hA hAH
      (hY n le_rfl).2 (P n) (hP n) (hambient n) (onto n) (honto n)
      (S n) (C n) (hC n) hcap
    let Y' : ∀ i,Matrix M (I i) F := Function.update Y (n+1) Z
    let S' : ℕ → G → Submodule F (K→F) := Function.update S (n+1)
      (fun g => S n g ⊔ ((B*Z)*C n g).mulVecLin.range)
    have y_le (i : ℕ) (hi : i≤n) : Y' i=Y i := by
      simp [Y',show i≠n+1 by omega]
    have s_le (i : ℕ) (hi : i≤n) : S' i=S i := by
      simp [S',show i≠n+1 by omega]
    refine ⟨Y',S',by rw [y_le _ (by omega),hY0],by rw [s_le _ (by omega),hS0],?_,?_,?_,?_⟩
    · intro i hi
      by_cases he : i=n+1
      · subst i
        simpa [Y'] using And.intro hZ hBZ
      · rw [y_le i (by omega)]
        exact hY i (by omega)
    · intro i hi
      by_cases he : i=n
      · subst i
        refine ⟨A,hA,?_,?_⟩
        · rwa [y_le n le_rfl]
        · simpa [Y'] using hAZ
      · rw [y_le i (by omega),y_le (i+1) (by omega)]
        exact hQ i (by omega)
    · intro i hi g
      by_cases he : i=n
      · subst i
        rw [s_le n le_rfl]
        simp [S',Y']
      · rw [s_le (i+1) (by omega),s_le i (by omega),y_le (i+1) (by omega)]
        exact hS i (by omega) g
    · intro i hi g
      by_cases he : i=n+1
      · subst i
        have hh := hF' g
        rw [hF n le_rfl g,add_assoc,← Finset.sum_range_succ] at hh
        change finrank F (S' (n+1) g) = _
        unfold S'
        rw [Function.update_self]
        exact hh
      · rw [s_le i (by omega)]
        exact hF i (by omega) g

#print axioms reverse_owner_chain
end
end RectangularH3.SmallWide.SplitReverse153
