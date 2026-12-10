import ResearchVerification.Friedland.SquareH2.HeadCoreFiniteKernel

/-! Faithful common-core lift. Only the core/border subsystem is
checked at 1009; cross sectors can be checked at a different prime. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreJointLift

open Matrix
open HeadCoreFiniteKernel (modM)
open scoped BigOperators

variable {h b c l s : ℕ}

def localVec {K : Type} (v : Fin c → K) (z : Fin b → K) : Fin (b+c) → K :=
  fun j => Sum.elim z v ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j)

def joint {K : Type} [Zero K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K) :
    Matrix (Fin s ⊕ (Fin h × Fin l)) (Fin c ⊕ (Fin h × Fin b)) K :=
  fun u j => match u,j with
    | .inl u, .inl j => C u j
    | .inl _, .inr _ => 0
    | .inr (i,u), .inl j => A i u (finSumFinEquiv (.inr j))
    | .inr (i,u), .inr (j,k) =>
        if i=j then A i u (finSumFinEquiv (.inl k)) else 0

theorem joint_map {K L : Type} [Semiring K] [Semiring L]
    (f : K →+* L) (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K) :
    (joint C A).map f=joint (C.map f) (fun i => (A i).map f) := by
  ext u j
  rcases u with u|⟨i,u⟩ <;> rcases j with j|⟨v,k⟩
  · rfl
  · simp [joint,Matrix.map_apply]
  · rfl
  · by_cases H : i=v <;> simp [joint,Matrix.map_apply,H]

theorem core_apply {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (u : Fin s) :
    (joint C A).mulVec f (.inl u)=C.mulVec (fun j => f (.inl j)) u := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,joint]

theorem local_apply {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (i : Fin h) (u : Fin l) :
    (joint C A).mulVec f (.inr (i,u))=
      (A i).mulVec (localVec (fun j => f (.inl j))
        (fun k => f (.inr (i,k)))) u := by
  classical
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp (fun j => A i u j*
    localVec (fun j => f (.inl j)) (fun k => f (.inr (i,k))) j)]
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,joint,localVec,e,
    ite_mul,add_comm]

theorem kernel {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (H : ∀ (v : Fin c → K) (z : Fin h → Fin b → K),C.mulVec v=0 →
      (∀ i,(A i).mulVec (localVec v (z i))=0) → v=0 ∧ ∀ i,z i=0)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (hf : (joint C A).mulVec f=0) : f=0 := by
  let v : Fin c → K := fun j => f (.inl j)
  let z : Fin h → Fin b → K := fun i j => f (.inr (i,j))
  have hc : C.mulVec v=0 := by
    funext u
    rw [← core_apply C A f u]
    exact congrFun hf (.inl u)
  have ha (i : Fin h) : (A i).mulVec (localVec v (z i))=0 := by
    funext u
    rw [← local_apply C A f i u]
    exact congrFun hf (.inr (i,u))
  obtain ⟨hv,hz⟩ := H v z hc ha
  funext j
  rcases j with j|⟨i,j⟩
  · exact congrFun hv j
  · exact congrFun (hz i) j

theorem complex_kernel {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (A : Matrix D Q ℤ)
    (H : ∀ v : Q → ZMod 1009,(modM A).mulVec v=0 → v=0)
    (v : Q → ℂ) (hv : (A.map (Int.castRingHom ℂ)).mulVec v=0) : v=0 := by
  classical
  have hs := ModularKernelLift.surjective A H
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hleft : B.transpose*(A.map (Int.castRingHom ℂ))=1 := by
    have hh := congrArg Matrix.transpose hB
    have ht : (A.transpose.map (Int.castRingHom ℂ)).transpose=
        A.map (Int.castRingHom ℂ) := by
      ext i j
      rfl
    rw [Matrix.transpose_mul] at hh
    change B.transpose * (A.transpose.map (Int.castRingHom ℂ)).transpose = (1 : Matrix Q Q ℂ).transpose at hh
    rw [ht,Matrix.transpose_one] at hh
    exact hh
  have hh := congrArg B.transpose.mulVec hv
  rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact hh

theorem complex_local_zero (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ)
    (H : ∀ (v : Fin c → ZMod 1009) (z : Fin h → Fin b → ZMod 1009),
      (modM C).mulVec v=0 →
      (∀ i,(modM (A i)).mulVec (HeadCoreFiniteKernel.localVec v (z i))=0) →
      v=0 ∧ ∀ i,z i=0)
    (v : Fin c → ℂ) (z : Fin h → Fin b → ℂ)
    (hc : (C.map (Int.castRingHom ℂ)).mulVec v=0)
    (ha : ∀ i,((A i).map (Int.castRingHom ℂ)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let J := joint C A
  have hJ (f : Fin c ⊕ (Fin h × Fin b) → ZMod 1009) (hf : (modM J).mulVec f=0) :
      f=0 := by
    apply kernel (modM C) (fun i => modM (A i)) H f
    change (J.map (Int.castRingHom (ZMod 1009))).mulVec f=0 at hf
    rw [show J=joint C A from rfl,joint_map] at hf
    exact hf
  let f : Fin c ⊕ (Fin h × Fin b) → ℂ := Sum.elim v (fun p => z p.1 p.2)
  have hf : (J.map (Int.castRingHom ℂ)).mulVec f=0 := by
    rw [show J=joint C A from rfl,joint_map]
    funext u
    rcases u with u|⟨i,u⟩
    · rw [core_apply]
      exact congrFun hc u
    · rw [local_apply]
      exact congrFun (ha i) u
  have hz := complex_kernel J hJ f hf
  exact ⟨by funext j; exact congrFun hz (.inl j),
    fun i => by funext j; exact congrFun hz (.inr (i,j))⟩

#print axioms complex_kernel
#print axioms complex_local_zero

end ResearchVerification.Friedland.SquareH2.HeadCoreJointLift
