import ResearchVerification.Friedland.RectH2.LocalParameters
import ResearchVerification.Friedland.RectH2.ActualPathBlocks
import ResearchVerification.Friedland.RectH2.TriangularRightChart
import ResearchVerification.Friedland.RectH2.JointEvaluationChart
import ResearchVerification.Friedland.RectH2.TriangularLeftChart
import ResearchVerification.Friedland.RectH2.PoleRepairLift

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
  ring

end ActualFloorZero

section AlignedActual
open WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart RegularRightChart

variable {A G B D : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D]
local notation "s" => (binaryLength (A:=A) (G:=G))
local notation "t" => (binaryLength (A:=B) (G:=D))

/-- Insert an arbitrary A-by-D array into the genuine old path
kernel. The other blocks vanish; low right paths have no output
equations. -/
def floorZeroFill (Z : Matrix A D ℂ) : Matrix (Input s) (Output t) ℂ :=
  fun i j => match i.1,j.1 with
    | .inl a,.inr d => Z a d
    | _,_ => 0

theorem floorZeroFill_paired (Z : Matrix A D ℂ) :
    paired s t (floorZeroFill (G:=G) (B:=B) Z)=0 := by
  apply (paired_zero_iff s t _).mpr
  intro g h
  rcases h with b|d
  · have hz : block s t (floorZeroFill (G:=G) (B:=B) Z) g (.inl b)=0 := by
      funext q
      rcases g with a|g <;> rfl
    rw [hz,Matrix.mulVec_zero]
  · funext q
    exact Fin.elim0 q.1

noncomputable def floorZeroResidual (Z : Matrix A D ℂ) : Residual s t :=
  ⟨floorZeroFill (G:=G) (B:=B) Z,
    LinearMap.mem_ker.mpr (floorZeroFill_paired (G:=G) (B:=B) Z)⟩

theorem floor_zero_residual_dimension :
    finrank ℂ (Residual s t)=Fintype.card A*Fintype.card D := by
  rw [GroupedPathKernel.grouped_kernel_dimension]
  simp [binaryLength,Fintype.sum_sum_type,Finset.sum_const]

/-- Realize the original floor-zero right pole block at regular
pairwise distinct nodes avoiding the given nonzero pole. -/
theorem exists_regular_right_pole (lam : ℂ) (hlam : lam≠0)
    (M : Matrix B D ℂ) :
    ∃ p : Param t → ℂ,MvPolynomial.eval p (regularPolePoly t lam)≠0 ∧
      ∀ b d,actualPoleMoment t p lam (lowOutput (A:=B) d)
        (highInput (G:=D) b)=M b d := by
  classical
  let T := TriangularRightChart.lengths (B:=B) (L:=D)
  let N := TriangularRightChart.Nodes B D
  obtain ⟨u,hu,hun,he⟩ := JointEvaluationChart.extend_nodes (J:=N)
    (fun _ : Unit => lam) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hlam)
  let n : N → ℂ := fun i => u (.inr i)
  have hi : Function.Injective n := fun i j h => Sum.inr.inj (hu h)
  have hn (i : N) : n i≠0 := hun (.inr i)
  have hl (i : N) : n i≠lam := by
    intro h
    have h' : u (Sum.inr i)=u (Sum.inl ()) := h.trans (he ()).symm
    have hh : (Sum.inr i : Unit ⊕ N)=Sum.inl () := hu h'
    cases hh
  let x (b : B) (i : Fin 4) := n (TriangularRightChart.highNode b i)
  let z (d : D) := n (TriangularRightChart.lowNode d)
  have hx (b : B) : Function.Injective (x b) := by
    intro i k h
    exact Fin.ext (congrArg (fun q : N => q.2.val) (hi h))
  have hxz (b : B) (i : Fin 4) (d : D) : x b i≠z d := by
    intro h
    have hh : (Sum.inl b : B ⊕ D)=Sum.inr d :=
      congrArg (fun q : N => q.1) (hi h)
    cases hh
  obtain ⟨beta,V,hV,hM⟩ := TriangularRightChart.prescribe_single_pole x z hx
    (fun b i => hn (TriangularRightChart.highNode b i))
    (fun d => hn (TriangularRightChart.lowNode d)) lam hlam
    (fun b i => hl (TriangularRightChart.highNode b i))
    (fun d => hl (TriangularRightChart.lowNode d)) hxz M
  have hnodes : TriangularRightChart.nodes x z=n := by
    funext q
    rcases q with ⟨g,i⟩
    rcases g with b|d
    · rfl
    · have h : i=0 := Subsingleton.elim (α := Fin 1) _ _
      subst i
      rfl
  let p : Param t → ℂ := Sum.elim (TriangularRightChart.nodes x z)
    (fun q => TriangularRightChart.weights beta q.1 q.2)
  have hV' : V*evaluation t 0 (node t p) (weight t p)=1 := hV
  have hnode : node t p=n := hnodes
  have hreg : MvPolynomial.eval p (regularPoly t)≠0 :=
    (regular_iff t p).mpr ⟨by rw [hnode]; exact hn,
      by rw [hnode]; exact hi,Matrix.det_ne_zero_of_left_inverse hV'⟩
  have hp : MvPolynomial.eval p (regularPolePoly t lam)≠0 :=
    (regularPole_iff t p lam).mpr ⟨hreg,by rw [hnode]; exact hl⟩
  have hI : V=canonicalInverse t p := canonical_unique t p hreg V hV'
  refine ⟨p,hp,?_⟩
  intro b d
  have he := hM b d
  rw [hI] at he
  exact he

/-- A fixed selector of G high-left coordinates. It is a valid
arbitrary left single-pole prescription of the original proof. -/
noncomputable def alignedLeft (f : G → A) : Matrix G (Input s) ℂ :=
  fun g i => if i=highInput (G:=G) (f g) then 1 else 0

/-- For aligned sizes, the actual right regular chart has the full
outer repair rank G*B. The old kernel has dimension A*D, so the
remaining kernel has exactly A*D-G*B dimensions. -/
theorem aligned_repair_rank_witness
    (f : G → A) (h : B → D) (hf : Function.Injective f)
    (hh : Function.Injective h) (lam : ℂ) (hlam : lam≠0) :
    ∃ p : Param t → ℂ,MvPolynomial.eval p (regularPolePoly t lam)≠0 ∧
      finrank ℂ (LinearMap.ker
        (actualPoleRepair s t (alignedLeft f) lam p))=
      Fintype.card A*Fintype.card D-Fintype.card G*Fintype.card B := by
  classical
  let M : Matrix B D ℂ := fun b d => if d=h b then 1 else 0
  obtain ⟨p,hp,hM⟩ := exists_regular_right_pole lam hlam M
  let R := actualPoleRepair s t (alignedLeft f) lam p
  have hsurj : Function.Surjective R := by
    intro Y
    let Z (a : A) (d : D) : ℂ :=
      if hq : ∃ q : G × B,(f q.1,h q.2)=(a,d) then
        Y ((Classical.choose hq).1,highInput (G:=D) (Classical.choose hq).2)
      else 0
    have hZ (g : G) (b : B) : Z (f g) (h b)=Y (g,highInput (G:=D) b) := by
      have hex : ∃ q : G × B,(f q.1,h q.2)=(f g,h b) := ⟨(g,b),rfl⟩
      dsimp only [Z]
      rw [dif_pos hex]
      have he := Classical.choose_spec hex
      have hq : Classical.choose hex=(g,b) :=
        Prod.ext (hf (congrArg Prod.fst he)) (hh (congrArg Prod.snd he))
      rw [hq]
    let X := floorZeroResidual (G:=G) (B:=B) Z
    refine ⟨X,?_⟩
    funext q
    rcases q with ⟨g,⟨b,i⟩⟩
    rcases b with b|d
    · have hi : i=(0:Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst i
      change (alignedLeft f*X.val*actualPoleMoment t p lam) g
        (highInput (G:=D) b)=Y (g,highInput (G:=D) b)
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      rw [Finset.sum_eq_single (highInput (G:=G) (f g))]
      · rw [show alignedLeft f g (highInput (G:=G) (f g))=1 from if_pos rfl]
        change (1:ℂ)*(X.val*actualPoleMoment t p lam)
          (highInput (G:=G) (f g)) (highInput (G:=D) b)=_
        rw [one_mul,Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_sum_type]
        change ((∑ c : B,∑ i : Fin 2,(0:ℂ)*
          actualPoleMoment t p lam ⟨.inl c,i⟩ (highInput (G:=D) b))+
          (∑ d : D,∑ i : Fin 1,Z (f g) d*
            actualPoleMoment t p lam ⟨.inr d,i⟩ (highInput (G:=D) b)))=_
        simp only [zero_mul,Finset.sum_const_zero,zero_add,Fin.sum_univ_one]
        have he (d : D) :
            actualPoleMoment t p lam (lowOutput (A:=B) d)
              (highInput (G:=D) b)=if d=h b then 1 else 0 := hM b d
        simp_rw [he]
        rw [Finset.sum_eq_single (h b)]
        · simpa only [ite_true,mul_one] using hZ g b
        · intro d _ hd
          simp [hd]
        · simp
      · intro i _ hi
        simp [alignedLeft,hi]
      · simp
    · exact Fin.elim0 i
  have hR := R.finrank_range_add_finrank_ker
  have hI : Fintype.card (Input t)=Fintype.card B := by
    simp [Input,binaryLength,Fintype.card_sigma]
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,
    Module.finrank_fintype_fun_eq_card,Fintype.card_prod,hI,
    floor_zero_residual_dimension] at hR
  exact ⟨p,hp,by rw [← hR, Nat.add_sub_cancel_left]⟩

/-- Close the right-hand scalar-test obligation for all aligned
floor-zero sizes satisfying the original residual dimension budget.
This no longer takes a repaired-kernel dimension witness as input. -/
theorem aligned_actual_scalar_tests
    (f : G → A) (h : B → D) (hf : Function.Injective f)
    (hh : Function.Injective h) (lam : ℂ) (hlam : lam≠0)
    (hbudget : Fintype.card A*Fintype.card D-Fintype.card G*Fintype.card B≤
      Fintype.card (Nodes t)) :
    ∃ p : Param t → ℂ,MvPolynomial.eval p (regularPolePoly t lam)≠0 ∧
      ∃ ell : Nodes t → Module.Dual ℂ (A ⊕ G → ℂ),
        ∀ X : Residual s t,actualPoleRepair s t (alignedLeft f) lam p X=0 →
          (∀ n,ell n (canonicalColumns s t p n X)=0) → X=0 := by
  apply exists_actual_pole_scalar_tests s t (alignedLeft f) lam
  · intro g k
    rcases g with a|g <;> rcases k with b|d <;> simp [binaryLength]
  · obtain ⟨p,hp,hdim⟩ := aligned_repair_rank_witness f h hf hh lam hlam
    refine ⟨p,hp,?_⟩
    rw [hdim]
    exact hbudget

end AlignedActual

section CommonAlignedChart
open WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart RegularRightChart SharedWeightOpen

variable {A G B D J : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] [Fintype J]
local notation "s" => (binaryLength (A:=A) (G:=G))
local notation "t" => (binaryLength (A:=B) (G:=D))

/-- Extend the regular right nodes to the original shared/extra
left labels while retaining the same fixed pole outside all nodes. -/
theorem extend_aligned_nodes (p : Param t → ℂ) (lam : ℂ) (hlam : lam≠0)
    (hp : MvPolynomial.eval p (regularPolePoly t lam)≠0) :
    ∃ z : Nodes t ⊕ J → ℂ, Function.Injective z ∧
      (∀ i,z i≠0) ∧ (∀ i,z i≠lam) ∧ (∀ i,z (.inl i)=node t p i) := by
  classical
  obtain ⟨hr,hl⟩ := (regularPole_iff t p lam).mp hp
  obtain ⟨hn,hi,_⟩ := (regular_iff t p).mp hr
  let u : Nodes t ⊕ Unit → ℂ := Sum.elim (node t p) (fun _ => lam)
  have hu : Function.Injective u := by
    intro a b hab
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (hi hab)
    · exact (hl a hab).elim
    · exact (hl b hab.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  have hun (i : Nodes t ⊕ Unit) : u i≠0 := by
    cases i with
    | inl i => exact hn i
    | inr i => exact hlam
  obtain ⟨v,hv,hvn,hve⟩ := JointEvaluationChart.extend_nodes (J:=J) u hu hun
  let emb : Nodes t ⊕ J → (Nodes t ⊕ Unit) ⊕ J :=
    Sum.elim (fun i => .inl (.inl i)) Sum.inr
  have he : Function.Injective emb := by
    intro a b hab
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj hab))
    · cases hab
    · cases hab
    · exact congrArg Sum.inr (Sum.inr.inj hab)
  refine ⟨v ∘ emb,hv.comp he,fun i => hvn (emb i),?_,?_⟩
  · intro i hi'
    have hEq : v (emb i)=v (.inl (.inr ())) := hi'.trans (hve (.inr ())).symm
    have hh := hv hEq
    rcases i with i|i <;> cases hh
  · intro i
    exact hve (.inl i)

/-- Original floor-zero aligned case with all geometric choices
assembled on the SAME actual chart. The only premises are the
original dimensions, injections of the smaller group sets,
and the original owner-label equivalence. -/
theorem spans_of_aligned_chart
    (f : G → A) (h : B → D) (hf : Function.Injective f) (hh : Function.Injective h)
    (e : Nodes t ⊕ J ≃ Index s 1)
    (own : Index s 1 → Bool) (hown : ∀ o : Nodes t,own (e (.inl o))=true)
    (hbudget : Fintype.card A*Fintype.card D-Fintype.card G*Fintype.card B≤
      Fintype.card (Nodes t)) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s)
      (K:=Output t ⊕ Input t) own := by
  classical
  let lam : ℂ := 1
  have hlam : lam≠0 := one_ne_zero
  obtain ⟨p,hp,ell,hell⟩ := aligned_actual_scalar_tests f h hf hh lam hlam hbudget
  obtain ⟨z,hzi,hzn,hzl,hze⟩ := extend_aligned_nodes (J:=J) p lam hlam hp
  let x : Index s 1 → ℂ := z ∘ e.symm
  let d : Nodes t → Index s 1 := fun o => e (.inl o)
  have hx : Function.Injective x := hzi.comp e.symm.injective
  have hn : ∀ n,x n≠0 := fun n => hzn (e.symm n)
  have hl : ∀ n,x n≠lam := fun n => hzl (e.symm n)
  have hxy : x ∘ d=node t p := by
    funext o
    simpa only [x,d,Function.comp_apply,Equiv.symm_apply_apply] using hze o
  let M : Matrix G A ℂ := fun g a => if a=f g then 1 else 0
  obtain ⟨Q,hQ,hopen⟩ := TriangularLeftChart.exists_fixed_single_pole_open
    x hx hn lam hlam hl M
  let K := LinearMap.ker (actualPoleRepair s t (alignedLeft f) lam p)
  let C : Nodes t → K →ₗ[ℂ] (A ⊕ G → ℂ) :=
    fun i => (canonicalColumns s t p i).comp K.subtype
  have hC : ∀ X : K,(∀ i,ell i (C i X)=0) → X=0 := by
    intro X hX
    apply Subtype.ext
    exact hell X.val (LinearMap.mem_ker.mp X.property) hX
  let : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
  obtain ⟨a,ha,hsep⟩ := exists_indexed_weights_with_open (E:=↥K) (G:=A ⊕ G) e
    (Module.finBasis ℂ K) C ell hC Q hQ
  obtain ⟨V,F,hV,hfix,hr,hM⟩ := hopen _ ha
  let alpha := LeftRankOpen.leftAlpha s e a
  have hV' : V*evaluation s 1 x alpha=1 := hV
  have hrow (o k : Output s) : F o (rowIndex s 1 k)=if o=k then 1 else 0 := by
    have hf' : ∀ b : A,rowIndex s 1 k≠TriangularLeftChart.highNode (L:=G) b 4 := by
      intro b he
      have hh' := congrArg (fun q : Index s 1 => q.2.val) he
      change 3*k.2.val=4 at hh'
      omega
    rw [hfix o _ (Or.inr hf')]
    simp only [(row_injective s 1).eq_iff]
  have h0 (o : Output s) (i : Input s) : F o (colIndex s 1 i)=0 := by
    rw [hfix o _ (Or.inr (fun b => Ne.symm
      (TriangularLeftChart.high_final_ne_col (L:=G) b i)))]
    exact if_neg (row_ne_col s 1 o i)
  have h1 (o : Output s) (i : Input s) : F o (oneIndex s 1 i)=0 := by
    have hf' : ∀ b : A,oneIndex s 1 i≠TriangularLeftChart.highNode (L:=G) b 4 := by
      intro b he
      have hh' := congrArg (fun q : Index s 1 => q.2.val) he
      change 3*i.2.val+2=4 at hh'
      omega
    rw [hfix o _ (Or.inr hf')]
    exact if_neg (row_ne_one s 1 o i)
  let P := (F*V)*diagonal (fun n => (x n-lam)⁻¹)*columns s 1 x alpha
  have hP (g : G) (i : Input s) :
      P (lowOutput (A:=A) g) i=alignedLeft f g i := by
    rcases i with ⟨k,j⟩
    rcases k with k|k
    · have hj : j=(0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      subst j
      have he := hM g k
      change P (lowOutput (A:=A) g) (highInput (G:=G) k)=M g k at he
      rw [he]
      change (if k=f g then 1 else 0)=
        if highInput (G:=G) k=highInput (G:=G) (f g) then 1 else 0
      have hk : highInput (G:=G) k=highInput (G:=G) (f g) ↔ k=f g := by
        constructor
        · intro hk'
          exact Sum.inl.inj (congrArg (fun i : Input s => i.1) hk')
        · rintro rfl
          rfl
      simp only [hk]
    · exact Fin.elim0 j
  let C0 : Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (G × B → ℂ) := {
    toFun := fun Y q => Y (lowOutput (A:=A) q.1) (highInput (G:=D) q.2)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hCA (X : Matrix (Input s) (Output t) ℂ) : C0 (paired s t X)=0 := by
    funext q
    exact floor_zero_cokernel_entry X q.1 q.2
  have hregular := ((regularPole_iff t p lam).mp hp).1
  let W := canonicalInverse t p
  let beta := weight t p
  have hW : W*evaluation t 0 (x ∘ d) beta=1 := by
    rw [hxy]
    exact canonical_left_inverse t p hregular
  have hkill (X : Matrix (Input s) (Output t) ℂ) (hX : paired s t X=0)
      (hRepair : C0 (P*X*(projection t 0 W*diagonal (fun o => (x (d o)-lam)⁻¹)*
        columns t 0 (x ∘ d) beta))=0)
      (hdiag : ∀ o,(columns s 1 x alpha*X*projection t 0 W) (d o) o=0) : X=0 := by
    let Y : Residual s t := ⟨X,LinearMap.mem_ker.mpr hX⟩
    have heq : (fun o : Nodes t => (x (d o)-lam)⁻¹)=
        (fun o : Nodes t => (node t p o-lam)⁻¹) := by
      funext o
      rw [show x (d o)=node t p o from congrFun hxy o]
    rw [hxy,heq] at hRepair
    change C0 (P*X*actualPoleMoment t p lam)=0 at hRepair
    have hR : actualPoleRepair s t (alignedLeft f) lam p Y=0 := by
      funext q
      rcases q with ⟨g,⟨k,j⟩⟩
      rcases k with k|k
      · have hj : j=(0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
        subst j
        have H := congrFun hRepair (g,k)
        change (P*X*actualPoleMoment t p lam) (lowOutput (A:=A) g)
          (highInput (G:=D) k)=0 at H
        change (alignedLeft f*X*actualPoleMoment t p lam) g
          (highInput (G:=D) k)=0
        have hprod : (P*X*actualPoleMoment t p lam) (lowOutput (A:=A) g)
            (highInput (G:=D) k)=
            (alignedLeft f*X*actualPoleMoment t p lam) g (highInput (G:=D) k) := by
          rw [Matrix.mul_assoc P X,Matrix.mul_assoc (alignedLeft f) X]
          apply Finset.sum_congr rfl
          intro i _
          exact congrArg (fun y : ℂ => y*(X*actualPoleMoment t p lam) i (highInput (G:=D) k)) (hP g i)
        rwa [← hprod]
      · exact Fin.elim0 j
    let YK : K := ⟨Y,LinearMap.mem_ker.mpr hR⟩
    have hY : YK=0 := by
      apply hsep YK
      intro o
      change testLin (canonicalColumns s t p) a Y o=0
      rw [← JointEvaluationChart.shared_diagonal s t p z hze
        ((regular_iff t p).mp hregular).1 a Y o]
      rw [← ResidualFactorization.diagonal_reindex s t e z a W X o]
      exact hdiag o
    have hY0 : Y=0 := congrArg Subtype.val hY
    exact congrArg Subtype.val hY0
  exact PoleRepairLift.spans_of_free_pole_chart s t own d hown x hx hn
    alpha beta V W hV' hW F hrow h0 h1 hr lam hl C0 hCA hkill
    (fun a b he => Sum.inl.inj (e.injective he))

end CommonAlignedChart

#print axioms extend_aligned_nodes
#print axioms spans_of_aligned_chart
#print axioms floorZeroFill_paired
#print axioms floor_zero_residual_dimension
#print axioms exists_regular_right_pole
#print axioms aligned_repair_rank_witness
#print axioms aligned_actual_scalar_tests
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
