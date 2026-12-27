import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Block
namespace RectangularH3.Gale
open Matrix LinearMap Module
noncomputable section

/-- §6.116. G consists of owners on which the *additional* functional is
not identically zero, not the active set of any private v. Use true, paired
(g,l,h) coordinates, with G active true owners, D actual cut slots and H
width of an original T_j chart. The resulting rank is exactly |G| |D|. -/
theorem u2_the_additional_receiver_really_removes_every_cut_column_for_each_and_only_each_owner_on_which_its_functional_is_nonzero_dec27
    {K G D H:Type}[Field K][Fintype G][Fintype D][Fintype H][DecidableEq G][DecidableEq D]
    (w:G→H→K)(active:∀g,∃h,w g h≠0):
    (show Matrix (G×D) ((G×D)×H) K from
      fun p q=>if p=q.1 then w p.1 q.2 else (0:K)).rank=Fintype.card G * Fintype.card D:=by
  classical
  let A:Matrix (G×D) ((G×D)×H) K:=fun p q=>if p=q.1 then w p.1 q.2 else 0
  change A.rank=_
  choose pick ok using active
  have onto:Function.Surjective A.mulVecLin:=by
    intro y
    let z:((G×D)×H)→K:=fun q=>if q.2=pick q.1.1 then y q.1/w q.1.1 q.2 else 0
    refine ⟨z,?_⟩
    funext p
    change ∑q,A p q*z q=y p
    rw [Finset.sum_eq_single (p,pick p.1)]
    · simp [A,z];field_simp [ok p.1]
    · intro q _ ne
      by_cases h:p=q.1
      · have diff:q.2≠pick p.1:=by intro hh;exact ne (Prod.ext h.symm hh)
        rcases q with ⟨q,i⟩;change p=q at h;subst q
        simp [A,z,diff]
      · simp [A,h]
    · simp
  rw [Matrix.rank,LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,Fintype.card_prod]

/-- §6.117: private and additional free mark coordinates are disjoint;
this supplies the sum of the actual ranks in the *same* marking table,
without treating the additional functional as a private-row annihilator. -/
theorem u2_true_disjoint_private_and_additional_mark_coordinates_contribute_at_least_the_sum_of_their_two_original_matrix_ranks_dec27
    {K I J G H:Type}[Field K][Fintype I][Fintype J][Fintype G][Fintype H]
    (A:Matrix I J K)(B:Matrix G H K):
    A.rank+B.rank≤(Matrix.fromBlocks A 0 0 B).rank:=by
  classical
  let U:=A.mulVecLin.range
  let V:=B.mulVecLin.range
  let T:= (Matrix.fromBlocks A 0 0 B).mulVecLin.range
  let F:U×V→ₗ[K] T:={
    toFun:=fun p=>⟨Sum.elim p.1.val p.2.val,by
      rcases p with ⟨⟨_,x,hx⟩,⟨_,y,hy⟩⟩
      subst_vars
      refine ⟨Sum.elim x y,?_⟩
      simp [Matrix.fromBlocks_mulVec,Function.comp_def]⟩
    map_add':=by intro a b;apply Subtype.ext;funext s;cases s <;> rfl
    map_smul':=by intro a b;apply Subtype.ext;funext s;cases s <;> rfl }
  have inj:Function.Injective F:=by
    intro u v eq
    have vals:=congrArg Subtype.val eq
    apply Prod.ext
    · apply Subtype.ext;funext i;exact congrFun vals (.inl i)
    · apply Subtype.ext;funext g;exact congrFun vals (.inr g)
  have cost:=LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod] at cost
end
end RectangularH3.Gale
