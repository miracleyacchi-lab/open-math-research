import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import FAV24ReceiverBlocks2039

open Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- A surjective literal rectangular matrix has a nonsingular square
minor of its actual columns. The selected columns are nonzero. No
external or free matrix completion is used. -/
theorem surjActualMinor2039 (A : Matrix I J ℂ) (fill : Function.Surjective A.mulVec) :
    ∃e:I↪J,(A.submatrix id e).det≠0 ∧ ∀i,(fun k=>A k (e i))≠0 := by
  classical
  let col : J→(I→ℂ) := fun j i=>A i j
  have sp : Submodule.span ℂ (Set.range col)=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨v,hv⟩ := fill x
    have eq : (∑j,v j • col j)=x := by
      funext i
      have h:=congrFun hv i
      change (∑j,v j*A i j)=x i
      simpa only [Matrix.mulVec,dotProduct,mul_comm] using h
    rw [←eq]
    exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  let B := Module.Basis.ofSpan sp
  have incl := Module.Basis.ofSpan_subset sp
  have hcol (i : _) : ∃j:J,col j=B i := incl ⟨i,rfl⟩
  choose j hj using hcol
  have inj : Function.Injective j := by
    intro u v h
    apply B.injective
    exact (hj u).symm.trans ((congrArg col h).trans (hj v))
  let _ : Finite _ := Finite.of_injective j inj
  let _ : Fintype _ := Fintype.ofFinite _
  have hc : Fintype.card _=Fintype.card I := by
    rw [←Module.finrank_eq_card_basis B,Module.finrank_fintype_fun_eq_card]
  let eq : I≃_ := Fintype.equivOfCardEq hc.symm
  let e : I↪J := eq.toEmbedding.trans ⟨j,inj⟩
  have hunit : IsUnit (A.submatrix id e) := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro x
    refine ⟨fun i=>B.repr x (eq i),?_⟩
    funext k
    change (∑i,A k (j (eq i))*B.repr x (eq i))=x k
    have hs : (∑i,B.repr x (eq i) • B (eq i))=x := by
      rw [Equiv.sum_comp eq (fun i=>B.repr x i • B i)]
      exact B.sum_repr x
    have h := congrFun hs k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    have eqcol (i:I) : A k (j (eq i))=B (eq i) k := congrFun (hj (eq i)) k
    simp_rw [eqcol,mul_comm] at ⊢
    exact h
  refine ⟨e,((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero,?_⟩
  intro i
  change col (j (eq i))≠0
  rw [hj]
  exact B.ne_zero _

/-- For the actual masked physical receiver block, every chosen basis
column has its true receiver tag. The same determinant is nonzero in
the unmasked true receiver rows. -/
theorem receiverActualMinor2039 {G : Type*} [DecidableEq G]
    (T : Matrix (G×I) J ℂ) (tag : J→G) (g:G)
    (fill : Function.Surjective (receiverBlock2039 T tag g).mulVec) :
    ∃e:I↪J,(∀i,tag (e i)=g) ∧ ((fun i j=>T (g,i) j : Matrix I J ℂ).submatrix id e).det≠0 := by
  obtain ⟨e,hnz,hcol⟩ := surjActualMinor2039 (receiverBlock2039 T tag g) fill
  have ht (i:I) : tag (e i)=g := by
    by_contra hn
    apply hcol i
    funext k
    exact if_neg hn
  have eq : ((receiverBlock2039 T tag g).submatrix id e)=((fun i j=>T (g,i) j : Matrix I J ℂ).submatrix id e) := by
    ext i j
    exact if_pos (ht j)
  exact ⟨e,ht,eq ▸ hnz⟩

#print axioms surjActualMinor2039
#print axioms receiverActualMinor2039
end
end RectangularH3.FA2039S
