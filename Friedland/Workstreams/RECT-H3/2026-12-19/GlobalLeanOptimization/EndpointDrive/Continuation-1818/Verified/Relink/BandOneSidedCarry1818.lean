import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open Matrix

variable {K D O I J Q P F : Type*} [Field K]
  [Fintype O] [Fintype I] [Fintype J] [Fintype Q] [Fintype P] [Fintype F]
  [DecidableEq F] [DecidableEq P]

def bandJoin1818 (u : O → K) (v : I → J → K) : O ⊕ (I × J) → K :=
  Sum.elim u (fun p => v p.1 p.2)

def bandCarry1818 {c : ℕ} (s : Fin c → D → K) (lo hi : ℕ)
    (R : Fin c → Matrix D O K) : Prop :=
  ∃ u : O → K,
    (∀ i : Fin c, lo ≤ i.val → i.val < hi → (R i).mulVec u = s i) ∧
    (u = 0 → ∀ i : Fin c, i.val < hi → s i = 0)

theorem band_step_onesided1818 {c : ℕ} (s : Fin c → D → K)
    (oldHi endHi nextLo : ℕ)
    (u : O → K) (v : I → J → K)
    (fresh : I → Matrix D J K)
    (read : Fin c → Matrix D (O ⊕ (I × J)) K)
    (A : Matrix Q (O ⊕ (I × J)) K) (N : Matrix (O ⊕ (I × J)) F K)
    (L : Matrix P Q K) (e : P ⊕ F ≃ O ⊕ (I × J))
    (hOldZero : u = 0 → ∀ i : Fin c, i.val < oldHi → s i = 0)
    (hFresh : ∀ i : Fin c, oldHi ≤ i.val → i.val < endHi →
      ∃ j : I, (fresh j).mulVec (v j) = s i)
    (hRead : ∀ i : Fin c, nextLo ≤ i.val → i.val < endHi →
      (read i).mulVec (bandJoin1818 u v) = s i)
    (hZero : A.mulVec (bandJoin1818 u v) = 0)
    (hFree : N.submatrix (fun f => e (.inr f)) id = 1)
    (hNorm : ∀ p j, (L * A) p (e j) =
      j.elim (fun q => (1 : Matrix P P K) p q) (fun q => -N (e (.inl p)) q)) :
    bandCarry1818 s nextLo endHi (fun i => read i * N) := by
  let w := bandJoin1818 u v
  let z : F → K := fun f => w (e (.inr f))
  have hZ : N.mulVec z = w :=
    kernel_reconstruct_of_normalized_table1200 A N L e hFree hNorm w hZero
  refine ⟨z, ?_, ?_⟩
  · intro i hlo hhi
    rw [← Matrix.mulVec_mulVec, hZ]
    exact hRead i hlo hhi
  · intro hz
    have hw : w = 0 := hZ.symm.trans (by rw [hz, Matrix.mulVec_zero])
    have hu : u = 0 := by
      funext o
      exact congrFun hw (.inl o)
    intro i hi
    by_cases h : i.val < oldHi
    · exact hOldZero hu i h
    · obtain ⟨j,hj⟩ := hFresh i (Nat.le_of_not_gt h) hi
      have hv : v j = 0 := by
        funext q
        exact congrFun hw (.inr (j,q))
      rw [hv, Matrix.mulVec_zero] at hj
      exact hj.symm

theorem band_terminal_onesided1818 {c : ℕ}
    (s : Fin c → D → K) (lo endHi : ℕ)
    (R : Fin c → Matrix D (Fin 0) K) (h : bandCarry1818 s lo endHi R)
    (i : Fin c) (hi : i.val < endHi) : s i = 0 := by
  obtain ⟨u,_,hu⟩ := h
  exact hu (funext fun f => Fin.elim0 f) i hi

#print axioms band_step_onesided1818
#print axioms band_terminal_onesided1818
end RectangularH3.LowDeficit.BAND
