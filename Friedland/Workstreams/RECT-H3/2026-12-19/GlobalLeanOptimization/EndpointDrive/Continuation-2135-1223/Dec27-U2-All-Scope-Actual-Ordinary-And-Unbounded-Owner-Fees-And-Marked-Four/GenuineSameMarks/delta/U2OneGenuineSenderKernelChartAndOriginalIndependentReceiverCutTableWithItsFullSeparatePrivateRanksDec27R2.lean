import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import SharedSpineActualMatrixCoordinatePivot
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
open scoped Classical
namespace RectangularH3.Gale
open Module Matrix LinearMap Submodule
open scoped BigOperators
noncomputable section
/-- The sender counted in the incidence argument consists of actual ambient
components M_i, not merely fine-slot vectors. Push the t kernel-basis vectors
through the *original* component summation. They are fixed before any
receiver marks; every genuine nonzero M lifts and has nonzero coordinates
on a single common projected basis (injectivity of its image is not needed). -/
theorem u2_one_basis_of_the_genuine_physical_sender_slot_kernel_fixed_before_all_receivers_parametrises_every_postmark_original_sender_component_relation_dec27
    {F:Type}[Field F]{E m d t:ℕ}(w:Fin (m+1)→Fin d→Fin E→F):
    let A:Matrix (Fin E) (Fin (m+1)×Fin d) F:=fun e q=>w q.1 q.2 e
    finrank F A.mulVecLin.ker=t →
    ∃bank:Fin t→Fin (m+1)→Fin E→F,∀M:Fin (m+1)→Fin E→F,
      (∀i,M i∈span F (Set.range (w i)))→(∑i,M i)=0→M≠0→
      ∃x:Fin t→F,x≠0 ∧ ∀i e,M i e=∑k,x k*bank k i e:=by
  classical
  intro A dim
  let U:=A.mulVecLin.ker
  let B:=Module.finBasisOfFinrankEq F U dim
  let component:((Fin (m+1)×Fin d)→F) →ₗ[F] (Fin (m+1)→Fin E→F):={
    toFun:=fun c i e=>∑l,c (i,l)*w i l e
    map_add':=by intro x y;funext i e;simp [add_mul,Finset.sum_add_distrib]
    map_smul':=by intro a x;funext i e;simp [Finset.mul_sum,mul_assoc] }
  let T:=component.comp U.subtype
  let bank:=fun k=>T (B k)
  refine ⟨bank,?_⟩
  intro M bel rel nz
  obtain ⟨c,hc⟩:∃c:Fin (m+1)→Fin d→F,∀i,∑l,c i l • w i l=M i:=by
    choose c hc using fun i=>(Submodule.mem_span_range_iff_exists_fun _).mp (bel i)
    exact ⟨c,hc⟩
  let coeff:=fun q:Fin (m+1)×Fin d=>c q.1 q.2
  have hit:component coeff=M:=by
    funext i e
    have h:=congrFun (hc i) e
    simpa only [component,LinearMap.coe_mk,AddHom.coe_mk,coeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  have ker:coeff∈U:=by
    apply LinearMap.mem_ker.mpr
    funext e
    change (∑q:Fin (m+1)×Fin d,w q.1 q.2 e*c q.1 q.2)=0
    rw [Fintype.sum_prod_type]
    have atRow(i:Fin (m+1)):(∑l,w i l e*c i l)=M i e:=by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun (hc i) e
    simp_rw [atRow]
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun rel e
  let u:U:=⟨coeff,ker⟩
  let x:Fin t→F:=fun k=>B.repr u k
  have rep:∑k,x k • bank k=M:=by
    have h:=congrArg T (B.sum_repr u)
    rw [map_sum] at h
    simp_rw [map_smul] at h
    exact h.trans hit
  refine ⟨x,?_,?_⟩
  · intro z;apply nz;rw [←rep,z];simp
  · intro i e
    have h:=congrFun (congrFun rep i) e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h.symm
end
end RectangularH3.Gale

namespace RectangularH3.Gale
open Matrix Module MvPolynomial
open scoped BigOperators
noncomputable section
/-- Keep the ranks from any successful specialization, all on the same
independent choice. Only a single original coordinate minor per tested
matrix is used. Different certificates may specialize at different x. -/
theorem u2_one_fixed_ambient_independent_mark_table_simultaneously_preserves_all_actual_matrix_ranks_seen_at_any_individual_witness_dec27
    {K F I D J:Type}[Field K][Field F][Algebra K F][Fintype I][Fintype D]
    (P:Matrix I D (MvPolynomial J K))(z x:J→F)(hz:AlgebraicIndependent K z):
    (P.map (MvPolynomial.aeval x)).rank≤(P.map (MvPolynomial.aeval z)).rank:=by
  classical
  let A:=P.map (MvPolynomial.aeval x)
  let n:=A.rank
  obtain ⟨_,_,_,rows,cols,minor⟩:=RectangularH3.SharedSpine.Literal.actual_matrix_rank_coordinate_pivot A n rfl
  let M:=P.submatrix (fun i=>rows (.inl i)) (fun j=>cols (.inl j))
  have nonzero:M.det≠0:=by
    intro hx;apply minor;change (M.map (MvPolynomial.aeval x)).det=0
    exact ((AlgHom.map_det (MvPolynomial.aeval x) M).symm).trans (by rw [hx,map_zero])
  have live:(M.map (MvPolynomial.aeval z)).det≠0:=by
    intro dead
    apply nonzero
    apply hz
    exact ((AlgHom.map_det (MvPolynomial.aeval z) M).trans dead).trans (map_zero _).symm
  have small:=Matrix.rank_submatrix_le (P.map (MvPolynomial.aeval z)) (fun i=>rows (.inl i)) (fun j=>cols (.inl j))
  change (M.map (MvPolynomial.aeval z)).rank≤_ at small
  rw [Matrix.rank_of_det_ne_zero live,Fintype.card_fin] at small
  exact small

/-- Literal receiver cuts B_j in the original owner banks. A single wire
injects the free (owner,cut,basis-vector) slots in the actual table. Pick
the first d true physical columns as the witness; the fixed generic z,
chosen before all M, has at least their rank. This does not invoke a
different/late witness for the geometric no-bad-dual condition. -/
theorem u2_the_true_original_marked_receiver_columns_simultaneously_keep_at_least_the_rank_of_all_the_first_d_distinct_native_cuts_on_the_same_preselected_table_dec27
    {K F J:Type}[Field K][Field F][Algebra K F]{E m d H:ℕ}(dh:d≤H)
    (wire:((Fin m×Fin d)×Fin H)↪J)(w:Fin m→Fin H→Fin E→K)(z:J→F)(hz:AlgebraicIndependent K z):
    let A:Matrix (Fin E) (Fin m×Fin d) F:=fun i q=>algebraMap K F (w q.1 (Fin.castLEEmb dh q.2) i)
    let B:Matrix (Fin E) (Fin m×Fin d) F:=fun i q=>∑h,z (wire (q,h))*algebraMap K F (w q.1 h i)
    A.rank≤B.rank:=by
  classical
  intro A B
  let P:Matrix (Fin E) (Fin m×Fin d) (MvPolynomial J K):=fun i q=>∑h,MvPolynomial.X (wire (q,h))*MvPolynomial.C (w q.1 h i)
  let choose:((Fin m×Fin d)×Fin H)→F:=fun u=>if u.2=Fin.castLEEmb dh u.1.2 then 1 else 0
  let x:J→F:=Function.extend wire choose (fun _=>0)
  have chose(u):x (wire u)=choose u:=wire.injective.extend_apply choose _ u
  have ax:P.map (MvPolynomial.aeval x)=A:=by
    ext i q;change MvPolynomial.aeval x (∑h,MvPolynomial.X (wire (q,h))*MvPolynomial.C (w q.1 h i))=_
    simp [map_sum,map_mul,chose,choose,A,Finset.sum_ite_eq']
  have bz:P.map (MvPolynomial.aeval z)=B:=by
    ext i q;change MvPolynomial.aeval z (∑h,MvPolynomial.X (wire (q,h))*MvPolynomial.C (w q.1 h i))=_
    simp [map_sum,map_mul,B]
  rw [←ax,←bz]
  exact u2_one_fixed_ambient_independent_mark_table_simultaneously_preserves_all_actual_matrix_ranks_seen_at_any_individual_witness_dec27 P z x hz
end
end RectangularH3.Gale

namespace RectangularH3.Gale
open Matrix Module LinearMap
open scoped BigOperators
noncomputable section

/-- The geometric sender can be common to all receivers. It is only their
literal (B,g) marking columns that need distinct physical slots. On their
actual diagonal table the individual ranks sum, without one independent
copy of the sender for each private row. -/
theorem u2_all_the_private_physical_rows_with_the_same_post_mark_sender_and_disjoint_original_mark_columns_contribute_the_sum_of_their_actual_ranks_dec27
    {K G R C:Type}[Field K][Fintype G][Fintype R][Fintype C][DecidableEq G]
    (A:G→Matrix R C K):(∑g,(A g).rank)≤(Matrix.blockDiagonal A).rank:=by
  classical
  let T:=(Matrix.blockDiagonal A).mulVecLin.range
  let U(g:G):=(A g).mulVecLin.range
  have capture(x:∀g,U g):(fun q:R×G => (x q.2).val q.1)∈T:=by
    have pre(g:G):∃w,(A g).mulVecLin w=(x g).val:=(x g).property
    choose w hw using pre
    refine ⟨fun q:C×G=>w q.2 q.1,?_⟩
    funext ⟨i,g⟩
    change ∑q:C×G, Matrix.blockDiagonal A (i,g) q*w q.2 q.1=(x g).val i
    rw [Fintype.sum_prod_type]
    have each(c:C):∑h:G,Matrix.blockDiagonal A (i,g) (c,h)*w h c=(A g) i c*w g c:=by
      rw [Finset.sum_eq_single g]
      · rw [Matrix.blockDiagonal_apply_eq]
      · intro h _ hg;rw [Matrix.blockDiagonal_apply_ne A i c hg.symm,zero_mul]
      · simp
    simp_rw [each]
    exact congrFun (hw g) i
  let pick:(∀g,U g)→ₗ[K]T:={
    toFun:=fun x=>⟨fun q=>(x q.2).val q.1,capture x⟩
    map_add':=by intro a b;rfl
    map_smul':=by intro a b;rfl }
  have inj:Function.Injective pick:=by
    intro a b eq
    have h:=congrArg Subtype.val eq
    funext g;apply Subtype.ext;funext i;exact congrFun h (i,g)
  have le:=LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_pi_fintype] at le
end
end RectangularH3.Gale

