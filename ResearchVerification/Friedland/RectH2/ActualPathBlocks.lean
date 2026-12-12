import ResearchVerification.Friedland.RectH2.WeightedMoments
import ResearchVerification.Friedland.RectH2.LaurentProjection
import ResearchVerification.Friedland.RectH2.PathDimensions

/-! RECT-H2, 206ad431 §3.1: identify the actual two surviving
Laurent products with the already checked canonical pair blocks.
The orientation of the canonical block is (right length,left length);
the two coordinate indices are interchanged accordingly. -/
namespace ResearchVerification.Friedland.RectH2.ActualPathBlocks

open Matrix WeightedMoments
open scoped BigOperators
variable {I J K G H N O : Type}

def selector [DecidableEq I] (f : J → I) : Matrix I J ℂ :=
  fun i j => if i=f j then 1 else 0

theorem right_select [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) (f : K → J) (i : I) (k : K) :
    (M*selector f) i k=M i (f k) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (f k)]
  · simp [selector]
  · intro j _ hj
    simp [selector,hj]
  · simp

theorem left_select [Fintype J] [DecidableEq I]
    (M : Matrix J K ℂ) (f : J → I) (hf : Function.Injective f)
    (j : J) (k : K) :
    (selector f*M) (f j) k=M j k := by
  classical
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [selector]
  · intro j' _ hj
    have hn : f j ≠ f j' := fun he => hj (hf he).symm
    simp [selector,hn]
  · simp

theorem left_outside [Fintype J] [DecidableEq I]
    (M : Matrix J K ℂ) (f : J → I) (i : I)
    (hi : ∀ j, i≠f j) (k : K) :
    (selector f*M) i k=0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp [selector,hi j]

theorem low_injective (s : G → ℕ) : Function.Injective (low s) := by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  have hg : g=h := congrArg Sigma.fst he
  subst h
  have hn : a.val=b.val := congrArg (fun q : Output s => q.2.val) he
  have hab : a=b := Fin.ext hn
  subst b
  rfl

theorem high_injective (s : G → ℕ) : Function.Injective (high s) := by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  have hg : g=h := congrArg Sigma.fst he
  subst h
  have hn : a.val+1=b.val+1 := congrArg (fun q : Output s => q.2.val) he
  have hab : a=b := Fin.ext (by omega)
  subst b
  rfl

/-- The actual block uses (right coordinate,left coordinate),
matching CanonicalMatrix.In. -/
def block (s : G → ℕ) (t : H → ℕ)
    (X : Matrix (Input s) (Output t) ℂ) (g : G) (h : H) :
    CanonicalMatrix.In (t h) (s g) → ℂ :=
  fun q => X ⟨g,q.2⟩ ⟨h,q.1⟩

section Blocks
variable [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

noncomputable def paired (s : G → ℕ) (t : H → ℕ)
    (X : Matrix (Input s) (Output t) ℂ) :
    Matrix (Output s) (Input t) ℂ :=
  selector (low s)*X*selector (low t)+
    selector (high s)*X*selector (high t)

theorem low_product (s : G → ℕ) (t : H → ℕ)
    (X : Matrix (Input s) (Output t) ℂ) (g : G) (h : H)
    (a : Fin (s g+1)) (b : Fin (t h)) :
    (selector (low s)*X*selector (low t)) ⟨g,a⟩ ⟨h,b⟩ =
      CanonicalMatrix.pad (t h) (s g) (block s t X g h) b.val a.val := by
  rw [right_select]
  have hb : b.val<t h+1 := by have H := b.isLt; omega
  by_cases ha : a.val<s g
  · let i : Input s := ⟨g,⟨a.val,ha⟩⟩
    have hi : low s i=⟨g,a⟩ := rfl
    rw [← hi,left_select X (low s) (low_injective s)]
    simp [CanonicalMatrix.pad,hb,ha,block,i,low]
  · have hn : ∀ i : Input s, (⟨g,a⟩ : Output s)≠low s i := by
      rintro ⟨g',a'⟩ he
      have hg : g=g' := congrArg Sigma.fst he
      subst g'
      have hv : a.val=a'.val := congrArg (fun q : Output s => q.2.val) he
      have H := a'.isLt
      omega
    rw [left_outside X (low s) ⟨g,a⟩ hn]
    simp [CanonicalMatrix.pad,hb,ha]

theorem high_product (s : G → ℕ) (t : H → ℕ)
    (X : Matrix (Input s) (Output t) ℂ) (g : G) (h : H)
    (a : Fin (s g+1)) (b : Fin (t h)) :
    (selector (high s)*X*selector (high t)) ⟨g,a⟩ ⟨h,b⟩ =
      if a.val=0 then 0 else
        CanonicalMatrix.pad (t h) (s g) (block s t X g h) (b.val+1) (a.val-1) := by
  rw [right_select]
  by_cases ha : a.val=0
  · have hn : ∀ i : Input s, (⟨g,a⟩ : Output s)≠high s i := by
      intro i he
      have hv : a.val=i.2.val+1 := congrArg (fun q : Output s => q.2.val) he
      omega
    rw [left_outside X (high s) ⟨g,a⟩ hn,if_pos ha]
  · have haj : a.val-1<s g := by have H := a.isLt; omega
    have hb : b.val+1<t h+1 := by have H := b.isLt; omega
    let i : Input s := ⟨g,⟨a.val-1,haj⟩⟩
    have hi : high s i=⟨g,a⟩ := by
      have he : (⟨a.val-1+1,by have H := a.isLt; omega⟩ : Fin (s g+1))=a :=
        Fin.ext (by change a.val-1+1=a.val; omega)
      change (⟨g,⟨a.val-1+1,by have H := a.isLt; omega⟩⟩ : Output s)=⟨g,a⟩
      rw [he]
    rw [← hi,left_select X (high s) (high_injective s),if_neg ha]
    simp [CanonicalMatrix.pad,hb,haj,block,i,high]

/-- Every entry of the actual pair of insertion products is the
corresponding checked canonical block, including boundary zeros. -/
theorem block_action (s : G → ℕ) (t : H → ℕ)
    (X : Matrix (Input s) (Output t) ℂ) (g : G) (h : H)
    (a : Fin (s g+1)) (b : Fin (t h)) :
    paired s t X ⟨g,a⟩ ⟨h,b⟩ =
      (CanonicalMatrix.pair (t h) (s g)).mulVec (block s t X g h) (b,a) := by
  rw [paired,Matrix.add_apply,low_product,high_product,CanonicalMatrix.action]

/-- No off-block equations are lost: all actual entries are indexed
by exactly these group pairs. -/
theorem paired_zero_iff (s : G → ℕ) (t : H → ℕ)
    (X : Matrix (Input s) (Output t) ℂ) :
    paired s t X=0 ↔
      ∀ g h, (CanonicalMatrix.pair (t h) (s g)).mulVec (block s t X g h)=0 := by
  constructor
  · intro he g h
    funext q
    rcases q with ⟨b,a⟩
    rw [← block_action s t X g h a b,he]
    rfl
  · intro he
    ext o i
    rcases o with ⟨g,a⟩
    rcases i with ⟨h,b⟩
    rw [block_action,he g h]
    rfl

theorem actual_kernel_parameters (s : G → ℕ) (t : H → ℕ)
    (X : Matrix (Input s) (Output t) ℂ) (hX : paired s t X=0) :
    ∀ g h, ∃ z : Fin (s g-t h) → ℂ, ∀ i j,
      CanonicalMatrix.pad (t h) (s g) (block s t X g h) i j =
        PathPencil.lift (t h) (s g) z i j := by
  intro g h
  exact CanonicalMatrix.actual_kernel_parameters (t h) (s g) _
    ((paired_zero_iff s t X).mp hX g h)

end Blocks

section Actual
variable [Fintype G] [Fintype H] [Fintype N] [Fintype O]
variable [DecidableEq G] [DecidableEq H] [DecidableEq N] [DecidableEq O]

/-- Substitute the actual evaluation factors into the Laurent
projection. Both surviving products are exactly the path selectors.
No independent freedom of the projected entries is postulated. -/
theorem actual_projected_paired
    (s : G → ℕ) (t : H → ℕ)
    (x : N → ℂ) (y : O → ℂ) (alpha : N → G → ℂ) (beta : O → H → ℂ)
    (V : Matrix (Index s 1) N ℂ) (W : Matrix (Index t 0) O ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hW : W*evaluation t 0 y beta=1)
    (hx : ∀ n, x n≠0) (hy : ∀ n, y n≠0)
    (X : Matrix (Input s) (Output t) ℂ) :
    projection s 1 V *
      LaurentProjection.laurentWeight x y
        (columns s 1 x alpha*X*projection t 0 W) *
      columns t 0 y beta = paired s t X := by
  rw [LaurentProjection.two_surviving_terms
    (projection s 1 V) (columns s 1 x alpha) X
    (projection t 0 W) (columns t 0 y beta) x y
    (moment_zero s 1 x alpha V hV) (moment_one s 1 x alpha V hV)
    (moment_zero t 0 y beta W hW) (moment_one t 0 y beta W hW)]
  rw [moment_two s 1 x alpha V hV,moment_two t 0 y beta W hW,
    moment_inverse s 1 x alpha V hV hx,moment_inverse t 0 y beta W hW hy]
  change selector (high s)*X*selector (high t)+
    selector (low s)*X*selector (low t)=_
  exact add_comm _ _

end Actual

#print axioms right_select
#print axioms left_select
#print axioms block_action
#print axioms paired_zero_iff
#print axioms actual_kernel_parameters
#print axioms actual_projected_paired
end ResearchVerification.Friedland.RectH2.ActualPathBlocks
