import ContactOpen
import Mathlib.Data.Fintype.EquivFin

/-!
# Genuine pair tangents and the radial-quotient flag

This proves the actual spanning assertion of CROSS_COST §1 for *all*
ordered t-label selections, including its MARKED §3 special case t=1.
The witness for each test uses a complementary rectangle; a single
common configuration follows from the determinant open.
-/

namespace RectangularH3.Contact

open MvPolynomial
variable {A B R T K : Type*} [Field K]

abbrev PairVar (A B R : Type*) := R × (A ⊕ B)
abbrev PairArm (A B R T : Type*) := R ⊕ (T × (A ⊕ B))

/-- Columns: all marked products, and the two genuine pair-tangent arms
at the selected labels.  Arms include the radial column; no rank credit
for a duplicate is assumed. -/
def pairMatrix (s : T ↪ R) (x : R → A → K) (y : R → B → K)
    [DecidableEq A] [DecidableEq B] : Matrix (A × B) (PairArm A B R T) K :=
  fun (i,j) u => match u with
    | .inl z => x z i * y z j
    | .inr (q,.inl a) => if i = a then y (s q) j else 0
    | .inr (q,.inr b) => if j = b then x (s q) i else 0

section Finite

variable [Fintype A] [Fintype B] [Fintype T] [Fintype R]
    [DecidableEq A] [DecidableEq B]

/-- Every standard target coordinate occurs as an actual column. -/
theorem surjective_of_basis_columns {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (M : Matrix I J K)
    (h : ∀ i, ∃ j, ∀ i', M i' j = if i' = i then 1 else 0) :
    Function.Surjective M.mulVec := by
  classical
  choose c hc using h
  let N : Matrix J I K := fun j i => if j = c i then 1 else 0
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨N,?_⟩
  ext i i'
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp [N,mul_ite,hc]

/-- At the special test point the selected pairs are coordinate pairs,
and the products at the other labels contain the full opposite rectangle. -/
theorem pairMatrix_witness (s : T ↪ R) (d : T ↪ A) (e : T ↪ B)
    (hc : (Fintype.card A - Fintype.card T) * (Fintype.card B - Fintype.card T)
      ≤ Fintype.card R - Fintype.card T) :
    ∃ x : R → A → K, ∃ y : R → B → K, Function.Surjective (pairMatrix s x y).mulVec := by
  classical
  let A' := (↥((Set.range d)ᶜ) : Type _)
  let B' := (↥((Set.range e)ᶜ) : Type _)
  let R' := (↥((Set.range s)ᶜ) : Type _)
  obtain ⟨h⟩ : Nonempty ((A' × B') ↪ R') := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [A',B',R',Fintype.card_prod,Fintype.card_compl_set,Fintype.card_range] using hc
  let f : A' × B' → R := fun p => (h p).val
  have hf : Function.Injective f := fun _ _ ht => h.injective (Subtype.ext ht)
  let u (i : A) := fun j : A => if j=i then (1:K) else 0
  let v (i : B) := fun j : B => if j=i then (1:K) else 0
  let x := Function.extend s (fun q => u (d q))
    (Function.extend f (fun p => u p.1.val) (fun _ => 0))
  let y := Function.extend s (fun q => v (e q))
    (Function.extend f (fun p => v p.2.val) (fun _ => 0))
  have hxs (q : T) : x (s q) = u (d q) := s.injective.extend_apply _ _ _
  have hys (q : T) : y (s q) = v (e q) := s.injective.extend_apply _ _ _
  have hxf (p : A' × B') : x (f p) = u p.1.val := by
    have hn : ¬∃ q, s q = f p := (h p).property
    unfold x
    rw [Function.extend_apply' _ _ _ hn, hf.extend_apply]
  have hyf (p : A' × B') : y (f p) = v p.2.val := by
    have hn : ¬∃ q, s q = f p := (h p).property
    unfold y
    rw [Function.extend_apply' _ _ _ hn, hf.extend_apply]
  refine ⟨x,y,surjective_of_basis_columns _ ?_⟩
  rintro ⟨i,j⟩
  by_cases hi : i ∈ Set.range d
  · obtain ⟨q,rfl⟩ := hi
    refine ⟨.inr (q,.inr j), ?_⟩
    rintro ⟨a,b⟩
    simp only [pairMatrix,hxs,u,Prod.mk.injEq]
    split_ifs <;> simp_all
  by_cases hj : j ∈ Set.range e
  · obtain ⟨q,rfl⟩ := hj
    refine ⟨.inr (q,.inl i), ?_⟩
    rintro ⟨a,b⟩
    simp only [pairMatrix,hys,v,Prod.mk.injEq]
    split_ifs <;> simp_all
  let p : A' × B' := (⟨i,hi⟩,⟨j,hj⟩)
  refine ⟨.inl (f p), ?_⟩
  rintro ⟨a,b⟩
  simp only [pairMatrix,hxf,hyf,u,v,p,Prod.mk.injEq]
  split_ifs <;> simp_all

/-- A joint polynomial map with precisely one common first and second
coordinate list. -/
noncomputable def polynomialPair (s : T ↪ R) :
    Matrix (A × B) (PairArm A B R T) (MvPolynomial (PairVar A B R) K) :=
  fun (i,j) u => match u with
    | .inl z => X (z,.inl i) * X (z,.inr j)
    | .inr (q,.inl a) => if i = a then X (s q,.inr j) else 0
    | .inr (q,.inr b) => if j = b then X (s q,.inl i) else 0

omit [Fintype A] [Fintype B] [Fintype T] [Fintype R] in
theorem polynomialPair_eval (s : T ↪ R) (z : PairVar A B R → K) :
    (polynomialPair s).map (eval z) =
    pairMatrix s (fun r i => z (r,.inl i)) (fun r j => z (r,.inr j)) := by
  ext ⟨i,j⟩ (r|⟨q,u|v⟩)
  · simp [Matrix.map_apply,polynomialPair,pairMatrix]
  · by_cases hh : i = u <;> simp [Matrix.map_apply,polynomialPair,pairMatrix,hh]
  · by_cases hh : j = v <;> simp [Matrix.map_apply,polynomialPair,pairMatrix,hh]

theorem generic_pair_span (s : T ↪ R) (d : T ↪ A) (e : T ↪ B)
    (hc : (Fintype.card A - Fintype.card T) * (Fintype.card B - Fintype.card T)
      ≤ Fintype.card R - Fintype.card T) :
    Generic (fun z : PairVar A B R → K =>
      Function.Surjective (pairMatrix s (fun r i => z (r,.inl i))
        (fun r j => z (r,.inr j))).mulVec) := by
  simp_rw [← polynomialPair_eval]
  apply generic_surjective
  obtain ⟨x,y,hxy⟩ := pairMatrix_witness (K := K) s d e hc
  refine ⟨fun (r,u) => u.elim (x r) (y r),?_⟩
  rw [polynomialPair_eval]
  exact hxy

theorem generic_all_pair_spans [Fintype (T ↪ R)] (d : T ↪ A) (e : T ↪ B)
    (hc : (Fintype.card A - Fintype.card T) * (Fintype.card B - Fintype.card T)
      ≤ Fintype.card R - Fintype.card T) :
    Generic (fun z : PairVar A B R → K =>
      ∀ s : T ↪ R, Function.Surjective (pairMatrix s (fun r i => z (r,.inl i))
        (fun r j => z (r,.inr j))).mulVec) :=
  generic_forall (fun s => generic_pair_span s d e hc)

end Finite

#print axioms generic_all_pair_spans
end RectangularH3.Contact
