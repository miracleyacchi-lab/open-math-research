import ResearchVerification.Friedland.CommonBorderGlue

/-! Width growth using the literal tangent matrix, with padded old
points and additional unrestricted points. The base and border witnesses
need not have equal factors before specialization. -/

namespace ResearchVerification.Friedland.TensorBorderGlue

open MvPolynomial
open scoped BigOperators

section Matrix

variable {Q D A B U : Type} [Fintype D] [Fintype U]
  {K : Type*} [Field K] [DecidableEq D]

/-- Extend a vector supported on a family of columns by adding the
coordinates over the fibers. This works even without injectivity. -/
theorem mulVec_column_extension (M : Matrix Q D K) (c : U → D) (v : U → K) (q : Q) :
    M.mulVec (fun d => ∑ u : U, if c u=d then v u else 0) q =
      ∑ u : U, M q (c u)*v u := by
  classical
  unfold Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [mul_ite]

/-- Row coverage and vanishing of the interior columns on the border
are enough to combine the two surjections. -/
theorem glue_covered (M : Matrix Q D K) (rowA : A → Q) (rowB : B → Q)
    (colA : U → D)
    (hcover : ∀ q, (∃ i, rowA i=q) ∨ (∃ j, rowB j=q))
    (hzero : ∀ j u, M (rowB j) (colA u)=0)
    (ha : Function.Surjective (M.submatrix rowA colA).mulVec)
    (hb : Function.Surjective (M.submatrix rowB id).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hb (fun j => T (rowB j))
  obtain ⟨u,hu⟩ := ha (fun i => T (rowA i)-M.mulVec v (rowA i))
  let w : D → K := fun d => ∑ j : U, if colA j=d then u j else 0
  refine ⟨v+w,?_⟩
  funext q
  have hadd : M.mulVec (v+w) q = M.mulVec v q+M.mulVec w q := by
    simp [Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  rw [hadd]
  rcases hcover q with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · have H := congrFun hu i
    have H' : M.mulVec w (rowA i) = T (rowA i)-M.mulVec v (rowA i) := by
      change M.mulVec (fun d => ∑ j : U, if colA j=d then u j else 0) (rowA i)=_
      rw [mulVec_column_extension]
      exact H
    rw [H']
    ring
  · have H : M.mulVec v (rowB j) = T (rowB j) := congrFun hv j
    have hw : M.mulVec w (rowB j) = ∑ k : U, M (rowB j) (colA k)*u k :=
      mulVec_column_extension M colA u (rowB j)
    rw [H,hw]
    simp [hzero]

end Matrix

variable {A B H R S : Type}
  [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]

abbrev Axis (B H : Type) := B ⊕ H
abbrev Pt (R S : Type) := R ⊕ S
abbrev OldCol (A B R : Type) := R × (A ⊕ (B ⊕ B))
abbrev FullCol (A B H R S : Type) :=
  Pt R S × (A ⊕ (Axis B H ⊕ Axis B H))
abbrev BaseRow (A B : Type) := A × B × B
abbrev BorderRow (A B H : Type) := A × ((H × Axis B H) ⊕ (B × H))
abbrev FullRow (A B H : Type) := A × Axis B H × Axis B H
abbrev Param (A B H R S : Type) :=
  OldCol A B R ⊕ (S × (A ⊕ (Axis B H ⊕ Axis B H)))

def oldRow (q : BaseRow A B) : FullRow A B H :=
  (q.1,.inl q.2.1,.inl q.2.2)

def newRow (q : BorderRow A B H) : FullRow A B H :=
  match q.2 with
  | .inl (h,k) => (q.1,.inr h,k)
  | .inr (j,h) => (q.1,.inl j,.inr h)

def oldCol (q : OldCol A B R) : FullCol A B H R S :=
  (.inl q.1,match q.2 with
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inl (.inl j))
  | .inr (.inr k) => .inr (.inr (.inl k)))

noncomputable def xp (t : Pt R S) (i : A) : MvPolynomial (Param A B H R S) ℂ :=
  match t with
  | .inl r => X (.inl (r,.inl i))
  | .inr s => X (.inr (s,.inl i))

noncomputable def yp (t : Pt R S) (j : Axis B H) : MvPolynomial (Param A B H R S) ℂ :=
  match t,j with
  | .inl r,.inl b => X (.inl (r,.inr (.inl b)))
  | .inl _,.inr _ => 0
  | .inr s,j => X (.inr (s,.inr (.inl j)))

noncomputable def zp (t : Pt R S) (k : Axis B H) : MvPolynomial (Param A B H R S) ℂ :=
  match t,k with
  | .inl r,.inl b => X (.inl (r,.inr (.inr b)))
  | .inl _,.inr _ => 0
  | .inr s,k => X (.inr (s,.inr (.inr k)))

/-- No free entries: each matrix coefficient is the product of two actual
factor entries, with the old long factors supported in the old block. -/
noncomputable def fullMatrix : Matrix (FullRow A B H) (FullCol A B H R S)
    (MvPolynomial (Param A B H R S) ℂ) :=
  fun q (t,d) => match d with
    | .inl i => if i=q.1 then yp t q.2.1*zp t q.2.2 else 0
    | .inr (.inl j) => if j=q.2.1 then xp t q.1*zp t q.2.2 else 0
    | .inr (.inr k) => if k=q.2.2 then xp t q.1*yp t q.2.1 else 0

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq A] [DecidableEq B] [DecidableEq H] in
/-- All the original tensor coordinates are covered by the disjoint old
block and its actual border. -/
theorem row_cover (q : FullRow A B H) :
    (∃ i : BaseRow A B, oldRow i=q) ∨ (∃ j : BorderRow A B H, newRow j=q) := by
  obtain ⟨i,j,k⟩ := q
  rcases j with j | j
  · rcases k with k | k
    · exact Or.inl ⟨(i,j,k),rfl⟩
    · exact Or.inr ⟨(i,.inr (j,k)),rfl⟩
  · exact Or.inr ⟨(i,.inl (j,k)),rfl⟩

omit [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] in
theorem old_column_zero (q : BorderRow A B H) (c : OldCol A B R) :
    (fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) (newRow q) (oldCol c)=0 := by
  rcases q with ⟨i,⟨j,k⟩|⟨j,k⟩⟩ <;>
    rcases c with ⟨t,a|b|c⟩ <;>
    simp [fullMatrix,newRow,oldCol,xp,yp,zp]

def BaseWitness : Prop :=
  ∃ x : Param A B H R S → ℂ,
    Function.Surjective (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).submatrix
      oldRow oldCol).map (eval x)).mulVec

def BorderWitness : Prop :=
  ∃ x : Param A B H R S → ℂ,
    Function.Surjective (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).submatrix
      newRow id).map (eval x)).mulVec

/-- Common specialization and the explicit zero block give the full
actual tangent spanning map from independently witnessed old and border
rank conditions. -/
theorem grow (hb : BaseWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S))
    (hr : BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) :
    ∃ x : Param A B H R S → ℂ,
      Function.Surjective ((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).map (eval x)).mulVec := by
  classical
  let M := fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)
  obtain ⟨x,hx,hy⟩ := CommonBorderGlue.common_specialization
    (M.submatrix oldRow oldCol) (M.submatrix newRow id) hb hr
  refine ⟨x,glue_covered (M.map (eval x)) oldRow newRow oldCol row_cover ?_ hx hy⟩
  intro j u
  simp [M,Matrix.map_apply,old_column_zero]

omit [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] in
/-- Entrywise evaluation equals the original tangent matrix used by the
existing conormal and finite-field verification modules. -/
theorem evaluate_full (x : Param A B H R S → ℂ) :
    (fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).map (eval x) =
      GroupedCollisionGlue.tangent
        (fun t i => eval x (xp t i)) (fun t j => eval x (yp t j))
        (fun t k => eval x (zp t k)) := by
  ext ⟨i,j,k⟩ ⟨t,d⟩
  rcases d with i'|j'|k'
  · by_cases h : i'=i <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]
  · by_cases h : j'=j <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]
  · by_cases h : k'=k <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]

#print axioms grow
#print axioms evaluate_full

end ResearchVerification.Friedland.TensorBorderGlue
