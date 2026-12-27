import U2AnActualTriangularOriginalGaleSenderCanBeAppendedBehindAllEarlierSendersInsideItsPermittedPrefixOfReceiverRowsByTheTrueFourteenAndPrefixBudgetDec27
namespace RectangularH3.Gale
open Module LinearMap Submodule
open scoped BigOperators
noncomputable section
/-- Joint *sparse* version of the all-coefficient pencil: all contributions
from sender i are restricted to V i, a nested prefix of the actual
receiver quotient plane. Different senders choose different allowed
entries of the same table. Full evaluation onto all of Q is NOT required.
At the last sender, squeeze the old image into the currently allowed
V and use its *residual* dimension, never replacing the earlier values. -/
theorem u2_the_actual_triangular_supported_native_gale_bank_has_one_injective_joint_coefficient_choice_on_all_original_senders_from_exactly_their_prefix_budgets_and_local_shared_fourteens_dec27
 {G Z Q:Type*}[AddCommGroup G][Module ℂ G][AddCommGroup Z][Module ℂ Z][FiniteDimensional ℂ Z]
 [AddCommGroup Q][Module ℂ Q][FiniteDimensional ℂ Q]
 (n:ℕ)(A:Fin n→G→ₗ[ℂ](Z→ₗ[ℂ]Q))(V:Fin n→Submodule ℂ Q)
 (nested:∀i j,i≤j→V i≤V j)
 (allowed:∀i g z,A i g z∈V i)
 (fourteen:∀i z,z≠0→∀q∈V i,∃g:G,A i g z=q)
 (budget:∀i:Fin n,(i.val+1)*finrank ℂ Z≤finrank ℂ (V i)):
 ∃g:Fin n→G,Function.Injective (fun z:Fin n→Z=>∑i:Fin n,A i (g i) (z i)):=by
 classical
 induction n with
 | zero=>exact ⟨Fin.elim0,fun _ _ _=>funext Fin.elim0⟩
 | succ n ih=>
  let l:=Fin.last n
  let T:=V l
  obtain ⟨old,ok⟩:=ih (fun i=>A i.castSucc) (fun i=>V i.castSucc)
    (fun i j ij=>nested _ _ ij) (fun i=>allowed _) (fun i=>fourteen _) (fun i=>budget _)
  let p:(Fin n→Z)→ₗ[ℂ]Q:=∑i:Fin n,(A i.castSucc (old i)).comp (LinearMap.proj i)
  have formula(v:Fin n→Z):p v=∑i:Fin n,A i.castSucc (old i) (v i):=by simp [p]
  have member(v:Fin n→Z):p v∈T:=by
   rw[formula]
   exact T.sum_mem (fun i _=>nested _ _ (Fin.le_last _) (allowed i.castSucc (old i) (v i)))
  let P:=p.codRestrict T member
  have one:Function.Injective P:=by
   intro z w eq
   exact ok (by rw [←formula,←formula];exact congrArg Subtype.val eq)
  let B:G→ₗ[ℂ](Z→ₗ[ℂ]T):={
    toFun:=fun g=>(A l g).codRestrict T (allowed l g)
    map_add':=by intro g h;ext z;change (A l (g+h)) z=_;simp
    map_smul':=by intro k g;ext z;change (A l (k•g)) z=_;simp }
  have enough:finrank ℂ (Fin n→Z)+finrank ℂ Z≤finrank ℂ T:=by
   have b:=budget l
   change (n+1)*finrank ℂ Z≤finrank ℂ T at b
   simpa [Module.finrank_pi_fintype,Nat.succ_mul] using b
  have good:∀z:Z,z≠0→Function.Surjective (fun g:G=>B g z):=by
   intro z nz v
   obtain ⟨g,eq⟩:=fourteen l z nz v.val v.property
   exact ⟨g,Subtype.ext eq⟩
  obtain ⟨gg,joined⟩:=u2_append_one_later_true_sender_into_just_its_permitted_earlier_receiver_prefix_without_replacing_any_previous_gale_coefficient_dec27 P one B enough good
  let all:=Fin.lastCases gg old
  have expand(z:Fin (n+1)→Z):
   ∑i:Fin (n+1),A i (all i) (z i)=p (fun i=>z i.castSucc)+A l gg (z l):=by
   rw [Fin.sum_univ_castSucc,formula]
   simp only [all,Fin.lastCases_castSucc,Fin.lastCases_last,l]
  refine ⟨all,?_⟩
  intro x y eq
  simp only [expand] at eq
  have same:((fun i:Fin n=>x i.castSucc),x l)=((fun i:Fin n=>y i.castSucc),y l):=by
   apply joined
   apply Subtype.ext
   exact eq
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · exact congrArg Prod.snd same
  · exact congrFun (congrArg Prod.fst same) j
end
end RectangularH3.Gale
