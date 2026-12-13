import ResearchVerification.Friedland.RectH2.LocalParameters
import ResearchVerification.Friedland.RectH2.ActualPathBlocks

/-! Pinned f1228468 §3, aligned floor-zero branch B≤D.
The abstract one-product repair is surjective when G≤A and B≤D.
The following is the exact finite linear algebra and dimension budget
of the original proof, not the actual pole realization. -/
namespace ResearchVerification.Friedland.RectH2.AlignedSingleProduct

open Matrix Module LocalParameters ActualPathBlocks
open scoped BigOperators

section Selection
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

theorem selector_leftInverse (f : J → I) (hf : Function.Injective f) :
    (selector f).transpose*selector f=1 := by
  ext i j
  rw [right_select,Matrix.one_apply]
  change (if f j=f i then (1:ℂ) else 0)=if i=j then 1 else 0
  by_cases he : i=j
  · subst j
    simp
  · have hne : f j≠f i := fun hh => he (hf hh).symm
    rw [if_neg hne,if_neg he]

end Selection

section Bridge

variable {A D G B : Type} [Fintype A] [Fintype D]

noncomputable def bridge (L : Matrix G A ℂ) (R : Matrix B D ℂ) :
    Matrix A D ℂ →ₗ[ℂ] Matrix G B ℂ where
  toFun X := L*X*R.transpose
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

variable [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]

/-- Literal right inverse of the original one-product map.
Both factor matrices must be full-row-rank; it is not enough to
prescribe independent entries of the projected normal. -/
theorem surjective_of_right_inverses (L : Matrix G A ℂ) (R : Matrix B D ℂ)
    (I : Matrix A G ℂ) (J : Matrix D B ℂ)
    (hL : L*I=1) (hR : R*J=1) :
    Function.Surjective (bridge L R) := by
  intro Y
  refine ⟨I*Y*J.transpose,?_⟩
  change L*(I*Y*J.transpose)*R.transpose=Y
  have hRt : J.transpose*R.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using
      congrArg (fun M : Matrix B B ℂ => M.transpose) hR
  calc
    _ = (L*I)*Y*(J.transpose*R.transpose) := by
      simp only [Matrix.mul_assoc]
    _ = Y := by rw [hL,hRt,Matrix.one_mul,Matrix.mul_one]

theorem exists_surjective_bridge [DecidableEq A] [DecidableEq D]
    (f : G → A) (g : B → D)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ L : Matrix G A ℂ, ∃ R : Matrix B D ℂ,
      Function.Surjective (bridge L R) := by
  refine ⟨(selector f).transpose,(selector g).transpose,?_⟩
  exact surjective_of_right_inverses _ _ (selector f) (selector g)
    (selector_leftInverse f hf) (selector_leftInverse g hg)

end Bridge

theorem matrix_dimension (m n : ℕ) :
    finrank ℂ (Matrix (Fin m) (Fin n) ℂ)=m*n := by
  change finrank ℂ (Fin m → Fin n → ℂ)=m*n
  simp [Module.finrank_pi_fintype,Module.finrank_fintype_fun_eq_card]

/-- Original one-product rank GB, residual dimension AD−GB.
The maps here have the actual four source and target dimensions. -/
theorem exists_kernel_dimension (a d g b : ℕ)
    (hga : g≤a) (hbd : b≤d) :
    ∃ L : Matrix (Fin g) (Fin a) ℂ, ∃ R : Matrix (Fin b) (Fin d) ℂ,
      Function.Surjective (bridge L R) ∧
      finrank ℂ (LinearMap.ker (bridge L R))=a*d-g*b := by
  let f : Fin g → Fin a := fun i => ⟨i.val,i.isLt.trans_le hga⟩
  let h : Fin b → Fin d := fun i => ⟨i.val,i.isLt.trans_le hbd⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin a => k.val) hij
  have hh : Function.Injective h := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin d => k.val) hij
  obtain ⟨L,R,hs⟩ := exists_surjective_bridge f h hf hh
  refine ⟨L,R,hs,?_⟩
  have H := (bridge L R).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,matrix_dimension,matrix_dimension] at H
  omega

/-- In the aligned gate A>G and B≤D, the signed slack identity
bounds the remaining kernel by the p shared scalar tests.
The actual jointly realizable pole coefficients and compatible
diagonal completion remain separate geometric obligations. -/
theorem aligned_budget (b T q p : ℕ)
    (h : NarrowChart b T q p) (ha : Aligned T p) :
    let a := (A b q).toNat
    let g := (G b q).toNat
    let r := (B T p).toNat
    let d := (D T p).toNat
    g≤a ∧ r≤d ∧ a*d-g*r≤p := by
  dsimp only
  have hA : 0≤A b q := le_of_lt h.left_pos
  have hG : 0≤G b q := le_of_lt h.positive_G
  have hB : 0≤B T p := le_of_lt ha.1
  have hD : 0≤D T p := hB.trans ha.2.2
  have hAG := h.positive_a0
  unfold a0 at hAG
  have hga : (G b q).toNat≤(A b q).toNat := by omega
  have hBD : B T p ≤ D T p := ha.2.2
  have hbd : (B T p).toNat≤(D T p).toNat := by omega
  have hmul : (G b q).toNat*(B T p).toNat≤
      (A b q).toNat*(D T p).toNat := Nat.mul_le_mul hga hbd
  have hbudget : (A b q).toNat*(D T p).toNat≤
      (G b q).toNat*(B T p).toNat+p := by
    have he := (signed_identities b T q p).2.2.2.2
    have hz : A b q*D T p≤G b q*B T p+(p:ℤ) := by
      linarith only [he,h.slack_nonneg]
    have hc : (((A b q).toNat*(D T p).toNat : ℕ):ℤ)≤
        (((G b q).toNat*(B T p).toNat+p : ℕ):ℤ) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Int.toNat_of_nonneg hA,
        Int.toNat_of_nonneg hG,Int.toNat_of_nonneg hB,Int.toNat_of_nonneg hD] using hz
    exact_mod_cast hc
  exact ⟨hga,hbd,by omega⟩

section ActualFloorZero
variable {A G B D : Type}

/-- The original floor-zero high/low path partition. This agrees
definitionally with the two triangular evaluation charts. -/
abbrev binaryLength : A ⊕ G → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

abbrev highInput (a : A) : WeightedMoments.Input (binaryLength (A:=A) (G:=G)) :=
  ⟨.inl a,(0 : Fin 1)⟩

abbrev lowOutput (g : G) : WeightedMoments.Output (binaryLength (A:=A) (G:=G)) :=
  ⟨.inr g,(0 : Fin 1)⟩

variable [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D]

local notation "s" => (binaryLength (A:=A) (G:=G))
local notation "t" => (binaryLength (A:=B) (G:=D))

/-- The only surviving first-stage kernel blocks are high-left,
low-right. A high/high block has the two independent equations
of the length-one canonical pair. -/
theorem floor_zero_high_block
    (X : Matrix (WeightedMoments.Input s) (WeightedMoments.Output t) ℂ)
    (hX : paired s t X=0) (a : A) (b : B) (j : Fin 2) :
    X (highInput (G:=G) a) ⟨.inl b,j⟩=0 := by
  let u := highInput (G:=G) a
  let v := highInput (G:=D) b
  have hlow : ∀ i : WeightedMoments.Input s,
      WeightedMoments.low s u ≠ WeightedMoments.high s i := by
    intro i he
    have hh := congrArg (fun q : WeightedMoments.Output s => q.2.val) he
    change 0=i.2.val+1 at hh
    omega
  have hhigh : ∀ i : WeightedMoments.Input s,
      WeightedMoments.high s u ≠ WeightedMoments.low s i := by
    rintro ⟨g,i⟩ he
    have hg : (Sum.inl a : A ⊕ G)=g :=
      congrArg (fun q : WeightedMoments.Output s => q.1) he
    subst g
    have hh := congrArg (fun q : WeightedMoments.Output s => q.2.val) he
    change 1=i.val at hh
    have hi : i.val<1 := i.isLt
    omega
  have h0 := congrArg (fun M : Matrix (WeightedMoments.Output s) (WeightedMoments.Input t) ℂ =>
    M (WeightedMoments.low s u) v) hX
  change paired s t X (WeightedMoments.low s u) v=0 at h0
  rw [paired,Matrix.add_apply,right_select,right_select,
    left_select _ _ (low_injective s),left_outside _ _ _ hlow,add_zero] at h0
  have h1 := congrArg (fun M : Matrix (WeightedMoments.Output s) (WeightedMoments.Input t) ℂ =>
    M (WeightedMoments.high s u) v) hX
  change paired s t X (WeightedMoments.high s u) v=0 at h1
  rw [paired,Matrix.add_apply,right_select,right_select,
    left_outside _ _ _ hhigh,left_select _ _ (high_injective s),zero_add] at h1
  by_cases hj : j.val=0
  · have he : j=(0:Fin 2) := Fin.ext hj
    subst j
    exact h0
  · have he : j=(1:Fin 2) := Fin.ext (by have hi := j.isLt; omega)
    subst j
    exact h1

/-- The low-left/high-right projected output is the actual
first-stage cokernel block: both insertion maps vanish there. -/
theorem floor_zero_cokernel_entry
    (X : Matrix (WeightedMoments.Input s) (WeightedMoments.Output t) ℂ)
    (g : G) (b : B) :
    paired s t X (lowOutput (A:=A) g) (highInput (G:=D) b)=0 := by
  have hl : ∀ i : WeightedMoments.Input s,
      lowOutput (A:=A) g ≠ WeightedMoments.low s i := by
    rintro ⟨a,i⟩ he
    rcases a with a|a
    · have hg : (Sum.inr g : A ⊕ G)=Sum.inl a :=
        congrArg (fun q : WeightedMoments.Output s => q.1) he
      cases hg
    · exact Fin.elim0 i
  have hh : ∀ i : WeightedMoments.Input s,
      lowOutput (A:=A) g ≠ WeightedMoments.high s i := by
    rintro ⟨a,i⟩ he
    rcases a with a|a
    · have hg : (Sum.inr g : A ⊕ G)=Sum.inl a :=
        congrArg (fun q : WeightedMoments.Output s => q.1) he
      cases hg
    · exact Fin.elim0 i
  rw [paired,Matrix.add_apply,right_select,right_select,
    left_outside X _ _ hl,left_outside X _ _ hh,add_zero]

/-- Pinned f1228468 §1, common floor zero: the genuine two-sided
pole product on the old kernel, projected to its cokernel, is
exactly the smaller repair product. Neither a generic rank
assumption nor an independent normal-entry hypothesis occurs. -/
theorem floor_zero_repair_entry
    (P : Matrix (WeightedMoments.Output s) (WeightedMoments.Input s) ℂ)
    (Q : Matrix (WeightedMoments.Output t) (WeightedMoments.Input t) ℂ)
    (X : Matrix (WeightedMoments.Input s) (WeightedMoments.Output t) ℂ)
    (hX : paired s t X=0) (g : G) (b : B) :
    (P*X*Q) (lowOutput (A:=A) g) (highInput (G:=D) b)=
      ∑ a : A,∑ d : D,
        P (lowOutput (A:=A) g) (highInput (G:=G) a) *
        X (highInput (G:=G) a) (lowOutput (A:=B) d) *
        Q (lowOutput (A:=B) d) (highInput (G:=D) b) := by
  classical
  rw [Matrix.mul_assoc P X Q,Matrix.mul_apply]
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change ((∑ a : A,∑ i : Fin 1,
    P (lowOutput (A:=A) g) ⟨.inl a,i⟩*
      (X*Q) ⟨.inl a,i⟩ (highInput (G:=D) b))+
    (∑ k : G,∑ i : Fin 0,
      P (lowOutput (A:=A) g) ⟨.inr k,i⟩*
        (X*Q) ⟨.inr k,i⟩ (highInput (G:=D) b)))=_
  simp only [Fin.sum_univ_one,Fin.sum_univ_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_sum_type]
  change P (lowOutput (A:=A) g) (highInput (G:=G) a)*
    ((∑ h : B,∑ i : Fin 2,
      X (highInput (G:=G) a) ⟨.inl h,i⟩*
        Q ⟨.inl h,i⟩ (highInput (G:=D) b))+
    (∑ d : D,∑ i : Fin 1,
      X (highInput (G:=G) a) ⟨.inr d,i⟩*
        Q ⟨.inr d,i⟩ (highInput (G:=D) b)))=_
  simp only [floor_zero_high_block X hX,zero_mul,Finset.sum_const_zero,
    zero_add,Fin.sum_univ_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change _=_
  ring

end ActualFloorZero

#print axioms floor_zero_high_block
#print axioms floor_zero_cokernel_entry
#print axioms floor_zero_repair_entry
#print axioms selector_leftInverse
#print axioms surjective_of_right_inverses
#print axioms exists_surjective_bridge
#print axioms matrix_dimension
#print axioms exists_kernel_dimension
#print axioms aligned_budget
end ResearchVerification.Friedland.RectH2.AlignedSingleProduct
