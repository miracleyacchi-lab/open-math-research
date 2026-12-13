import ResearchVerification.Friedland.RectH2.DenseInverseLift

/-! Original f1228468 §4: the dense-right case uses disjoint supports
of one, two or three nodes. The annihilator is the group sum, and
the two actual factor matrices are bases of its kernel. The three
moments 1, x and 1/x eliminate every vector on such supports. -/
namespace ResearchVerification.Friedland.RectH2.DenseSupportMoments

open Matrix WeightedMoments ActualPathBlocks
open scoped BigOperators

section Factors
variable {G : Type} [Fintype G] [DecidableEq G]

def support (a : G → ℕ) : Matrix G (Output a) ℂ :=
  fun g n => if n.1=g then 1 else 0

def firstIndex (a : G → ℕ) (i : Input a) : Output a := ⟨i.1,0⟩

noncomputable def factor (a : G → ℕ) : Matrix (Output a) (Input a) ℂ :=
  selector (high a)-selector (firstIndex a)

noncomputable def leftInverse (a : G → ℕ) : Matrix (Input a) (Output a) ℂ :=
  (selector (high a)).transpose

omit [Fintype G] [DecidableEq G] in
theorem first_ne_high (a : G → ℕ) (i j : Input a) :
    firstIndex a i≠high a j := by
  intro h
  have he := congrArg (fun n : Output a => n.2.val) h
  change 0=j.2.val+1 at he
  omega

theorem factor_annihilator (a : G → ℕ) :
    support a*factor a=0 := by
  rw [factor,Matrix.mul_sub]
  ext g i
  rw [Matrix.sub_apply,right_select,right_select]
  change (if i.1=g then (1:ℂ) else 0)-
    (if i.1=g then 1 else 0)=0
  exact sub_self _

theorem factor_left_inverse (a : G → ℕ) :
    leftInverse a*factor a=1 := by
  rw [factor,Matrix.mul_sub]
  ext i j
  rw [Matrix.sub_apply,right_select,right_select,Matrix.one_apply]
  change (if high a j=high a i then (1:ℂ) else 0)-
    (if firstIndex a j=high a i then 1 else 0)=if i=j then 1 else 0
  rw [if_neg (first_ne_high a j i),sub_zero]
  by_cases hij : i=j
  · subst j
    simp
  · have hn : high a j≠high a i := fun he => hij ((high_injective a he).symm)
    rw [if_neg hn,if_neg hij]

end Factors

section Moments
variable {G : Type} [Fintype G] [DecidableEq G]

/-- The actual support matrix extracts each weighted group sum. -/
theorem weighted_action (a : G → ℕ) (w v : Output a → ℂ) (g : G) :
    ((support a*diagonal w).mulVec v) g=
      ∑ j : Fin (a g+1),w ⟨g,j⟩*v ⟨g,j⟩ := by
  change (∑ n : Output a,(support a*diagonal w) g n*v n)=_
  simp only [Matrix.mul_diagonal,Fintype.sum_sigma,support]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    apply Finset.sum_eq_zero
    intro j _
    simp [hne]
  · simp

theorem plain_action (a : G → ℕ) (v : Output a → ℂ) (g : G) :
    (support a).mulVec v g=∑ j : Fin (a g+1),v ⟨g,j⟩ := by
  have h := weighted_action a (fun _ => (1:ℂ)) v g
  rw [Matrix.diagonal_one,Matrix.mul_one] at h
  simpa only [one_mul] using h

/-- On every support there are at most three distinct nonzero nodes.
Multiplication by 1/x reduces the three moments to the ordinary
Vandermonde system of degrees 0,1,2, truncated at the actual size. -/
theorem three_moments_zero (a : G → ℕ) (x : Output a → ℂ)
    (ha : ∀ g,a g≤2) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (v : Output a → ℂ)
    (h0 : (support a).mulVec v=0)
    (h1 : (support a*diagonal x).mulVec v=0)
    (h2 : (support a*diagonal (fun n => (x n)⁻¹)).mulVec v=0) :
    v=0 := by
  funext n
  obtain ⟨g,j⟩ := n
  have hA : (∑ i : Fin (a g+1),v ⟨g,i⟩)=0 :=
    (plain_action a v g).symm.trans (congrFun h0 g)
  have hB : (∑ i : Fin (a g+1),x ⟨g,i⟩*v ⟨g,i⟩)=0 :=
    (weighted_action a x v g).symm.trans (congrFun h1 g)
  have hC : (∑ i : Fin (a g+1),(x ⟨g,i⟩)⁻¹*v ⟨g,i⟩)=0 :=
    (weighted_action a (fun n => (x n)⁻¹) v g).symm.trans (congrFun h2 g)
  let f : Fin (a g+1) → ℂ := fun i => x ⟨g,i⟩
  let w : Fin (a g+1) → ℂ := fun i => (x ⟨g,i⟩)⁻¹*v ⟨g,i⟩
  have hf : Function.Injective f := by
    intro i k he
    have he' := hx he
    exact Fin.ext (congrArg (fun n : Output a => n.2.val) he')
  have hp (i : Fin (a g+1)) :
      (∑ k : Fin (a g+1),w k*f k^i.val)=0 := by
    have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 := by
      have hh := i.isLt
      have hsmall := ha g
      omega
    rcases hi with hi|hi|hi
    · simpa only [hi,pow_zero,mul_one,w] using hC
    · rw [hi]
      calc
        _ = ∑ k : Fin (a g+1),v ⟨g,k⟩ := by
          apply Finset.sum_congr rfl
          intro k _
          change (x ⟨g,k⟩)⁻¹*v ⟨g,k⟩*x ⟨g,k⟩^1=_
          calc
            _ = ((x ⟨g,k⟩)⁻¹*x ⟨g,k⟩)*v ⟨g,k⟩ := by ring
            _ = _ := by rw [inv_mul_cancel₀ (hn ⟨g,k⟩),one_mul]
        _ = 0 := hA
    · rw [hi]
      calc
        _ = ∑ k : Fin (a g+1),x ⟨g,k⟩*v ⟨g,k⟩ := by
          apply Finset.sum_congr rfl
          intro k _
          change (x ⟨g,k⟩)⁻¹*v ⟨g,k⟩*x ⟨g,k⟩^2=_
          calc
            _ = ((x ⟨g,k⟩)⁻¹*x ⟨g,k⟩)*(x ⟨g,k⟩*v ⟨g,k⟩) := by ring
            _ = _ := by rw [inv_mul_cancel₀ (hn ⟨g,k⟩),one_mul]
        _ = 0 := hB
  have hw := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hp
  have hz := congrFun hw j
  change (x ⟨g,j⟩)⁻¹*v ⟨g,j⟩=0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (hn ⟨g,j⟩))

theorem three_moments_columns {W : Type}
    (a : G → ℕ) (x : Output a → ℂ)
    (ha : ∀ g,a g≤2) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (M : Matrix (Output a) W ℂ)
    (h0 : support a*M=0)
    (h1 : support a*diagonal x*M=0)
    (h2 : support a*diagonal (fun n => (x n)⁻¹)*M=0) : M=0 := by
  ext n j
  let v : Output a → ℂ := fun i => M i j
  have hv0 : (support a).mulVec v=0 := by
    funext g
    exact congrFun (congrFun h0 g) j
  have hv1 : (support a*diagonal x).mulVec v=0 := by
    funext g
    exact congrFun (congrFun h1 g) j
  have hv2 : (support a*diagonal (fun i => (x i)⁻¹)).mulVec v=0 := by
    funext g
    exact congrFun (congrFun h2 g) j
  exact congrFun (three_moments_zero a x ha hx hn v hv0 hv1 hv2) n

end Moments

section Cross
variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

/-- First kill the columns after the reciprocal right projection,
then apply the same three-moment argument to the rows. This is the
exact original injective cross product, with no free-normal entries. -/
theorem reciprocal_cross_kill (a : G → ℕ) (b : H → ℕ)
    (x : Output a → ℂ) (y : Output b → ℂ)
    (ha : ∀ g,a g≤2) (hb : ∀ h,b h≤2)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hnx : ∀ n,x n≠0) (hny : ∀ o,y o≠0)
    (M : Matrix (Output a) (Output b) ℂ)
    (hL0 : support a*M=0) (hR0 : M*(support b).transpose=0)
    (hL1 : support a*diagonal x*M=0)
    (hR1 : M*diagonal y*(support b).transpose=0)
    (hc : (support a*diagonal (fun n => (x n)⁻¹))*M*
      (diagonal (fun o => (y o)⁻¹)*(support b).transpose)=0) : M=0 := by
  let B := diagonal (fun o => (y o)⁻¹)*(support b).transpose
  have h0 : support a*(M*B)=0 := by rw [← Matrix.mul_assoc,hL0,Matrix.zero_mul]
  have h1 : support a*diagonal x*(M*B)=0 := by
    rw [← Matrix.mul_assoc,hL1,Matrix.zero_mul]
  have h2 : support a*diagonal (fun n => (x n)⁻¹)*(M*B)=0 := by
    rw [← Matrix.mul_assoc]
    exact hc
  have hMB := three_moments_columns a x ha hx hnx (M*B) h0 h1 h2
  have hMt : M.transpose=0 := by
    apply three_moments_columns b y hb hy hny
    · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using
        congrArg (fun A : Matrix (Output a) H ℂ => A.transpose) hR0
    · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose,
        Matrix.transpose_zero,← Matrix.mul_assoc] using
        congrArg (fun A : Matrix (Output a) H ℂ => A.transpose) hR1
    · simpa only [B,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose,
        Matrix.transpose_zero] using
        congrArg (fun A : Matrix (Output a) H ℂ => A.transpose) hMB
  simpa only [Matrix.transpose_transpose,Matrix.transpose_zero] using
    congrArg (fun A : Matrix (Output b) (Output a) ℂ => A.transpose) hMt

end Cross

#print axioms first_ne_high
#print axioms factor_annihilator
#print axioms factor_left_inverse
#print axioms weighted_action
#print axioms plain_action
#print axioms three_moments_zero
#print axioms three_moments_columns
#print axioms reciprocal_cross_kill
end ResearchVerification.Friedland.RectH2.DenseSupportMoments
