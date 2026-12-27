import U2LowDActualAnchorSubset1232
import M2TrueEigenRadialMarks6592135
import Mathlib.Tactic.LinearCombination
namespace RectangularH3.Gale
open LinearMap Module
open scoped BigOperators
noncomputable section
/-- The read for every owner is the literal *same* linear operation
interrogating the original tensor form, with exactly 2b+A0 coordinates. -/
def m2LargeCommonRead6592135 {b f A0:ℕ}(free:Fin A0→Fin f)
    (L:Fin f→Module.End ℂ (Fin b→ℂ))(g:Fin b→ℂ):
    (Fin b→M2TrueAxis6592135 f→ℂ)→ₗ[ℂ]((Fin b→ℂ)×(Fin b→ℂ))×(Fin A0→ℂ) where
  toFun F:=((fun i=>F i (.inl 0),fun i=>F i (.inl 1)),fun s=>
    m2ActualPairForm6592135 (fun j=>F j (.inr (free s))) g+
    m2ActualPairForm6592135 (fun j=>F j (.inl 0)) (L (free s) g))
  map_add' F G:=by
    apply Prod.ext
    · rfl
    · funext s
      change (∑j,g j*(F j (.inr (free s))+G j (.inr (free s))))+
        (∑j,L (free s) g j*(F j (.inl 0)+G j (.inl 0)))=_
      simp [m2ActualPairForm6592135,mul_add,Finset.sum_add_distrib,add_assoc,add_left_comm]
  map_smul' c F:=by
    apply Prod.ext
    · rfl
    · funext s
      simp [m2ActualPairForm6592135,Finset.mul_sum,mul_add,mul_left_comm]

/-- V24 6.108/6.110: actual owner Ann at one fixed set of pair marks maps
to the original pre-cut space, solves every selected anchor constraint,
and the read is injective on that owner's Ann. No eigenspace chart or
free-row parameter has been silently varied between owners. -/
theorem m2_large_ann_joint_recovery6592135 {b f u A0:ℕ}(select:Fin u↪Fin f)
    (free:Fin A0→Fin f)(cover:∀t,(∃s,select s=t)∨(∃s,free s=t))
    (v w:Fin b→ℂ)(hv:Function.Injective v)(θ:Fin f→Fin (b-1)→ℂ)
    (β:(Fin b→ℂ)→ₗ[ℂ]ℂ)(basis:∀_:Fin f,Basis (Fin (b-1)) ℂ (ker β))
    (L:Fin f→Module.End ℂ (Fin b→ℂ))(g:Fin b→ℂ)(βg:β g=1)
    (βi:∀i:Fin b,β (Pi.single i 1)=1)(heig:∀t l,L t ((basis t l).val)=θ t l • ((basis t l).val))
    (Y:Fin u→Fin b→ℂ)(anc:∀s,Y s-L (select s) (Y s)=g)(norm:∀s,β (Y s)=1)
    (i:Fin b)(F:Fin b→M2TrueAxis6592135 f→ℂ)
    (hann:Nodal.Ann (m2PartialXLarge6592135 select w v θ)
      (m2PartialYLarge6592135 (fun t l=>(basis t l).val) Y) (.inl i) F):
    let read:=m2LargeCommonRead6592135 free L g F
    let R:=m2ActualPairForm6592135 read.1.1
    read.1.1 i=0 ∧ (∀j,read.1.2 j=(w j-w i)/(v i-v j)*read.1.1 j) ∧
    (∀s,read.2 s=R (L (free s) (Pi.single i 1))) ∧
    (∀s,R (g+L (select s) (Pi.single i 1))=0) ∧ (read=0→F=0):=by
  obtain ⟨own,rad,sl,ev,ay⟩:=m2_general_large_exact_source6592135 select v w hv θ _ Y i F hann
  let R:=m2ActualPairForm6592135 (fun j=>F j (.inl 0))
  let A:=fun t:Fin f=>m2ActualPairForm6592135 (fun j=>F j (.inr t))
  let read:=m2LargeCommonRead6592135 free L g F
  have fr(s:Fin A0)(y:Fin b→ℂ):A (free s) y+R (L (free s) y)=(read.2 s)*β y:=by
    obtain ⟨k,hk⟩:=(m2_eigenmarks_iff_beta_row6592135 β (L (free s)) g βg (basis _) (θ _) (heig _) R (A _)).mp (ev _)
    have hg:=hk g
    rw [βg,mul_one] at hg
    exact (hk y).trans (congrArg (fun q=>q*β y) hg.symm)
  have an(s:Fin u)(y:Fin b→ℂ):A (select s) y+R (L (select s) y)=-(R g)*β y:=
    (m2_anchored_eigenmarks_iff6592135 β (L (select s)) g (Y s) βg (anc s) (norm s) (basis _) (θ _) (heig _) R (A _)).mp ⟨ev _,ay s⟩ y
  have Ai(t:Fin f):A t (Pi.single i 1)=0:=(m2_actual_pair_form_basis6592135 _ _).trans (own _)
  refine ⟨own _,sl,fun s=>?_,fun s=>?_,?_⟩
  · have h:=fr s (Pi.single i 1)
    change read.2 s=R (L (free s) (Pi.single i 1))
    simpa only [Ai,zero_add,βi,mul_one] using h.symm
  · have h:=an s (Pi.single i 1)
    rw [Ai,zero_add,βi,mul_one] at h
    change R (g+L (select s) (Pi.single i 1))=0
    rw [map_add,h,add_neg_cancel]
  · intro zero
    have h0(j:Fin b):F j (.inl 0)=0:=congrArg (fun x:((Fin b→ℂ)×(Fin b→ℂ))×(Fin A0→ℂ)=>x.1.1 j) zero
    have h1(j:Fin b):F j (.inl 1)=0:=congrArg (fun x:((Fin b→ℂ)×(Fin b→ℂ))×(Fin A0→ℂ)=>x.1.2 j) zero
    have hz(s:Fin A0):read.2 s=0:=congrArg (fun x:((Fin b→ℂ)×(Fin b→ℂ))×(Fin A0→ℂ)=>x.2 s) zero
    have Rs(y):R y=0:=by simp [R,m2ActualPairForm6592135,h0]
    funext j a
    rcases a with t|t
    · fin_cases t
      · exact h0 j
      · exact h1 j
      · change F j (.inl 2)=0
        simpa only [h0,h1,mul_zero,zero_add] using rad j
    · show F j (.inr t)=0
      rw [←m2_actual_pair_form_basis6592135 (fun z=>F z (.inr t)) j]
      change A t (Pi.single j 1)=0
      rcases cover t with ⟨s,rfl⟩|⟨s,rfl⟩
      · simpa only [Rs,add_zero,neg_zero,zero_mul] using an s (Pi.single j 1)
      · simpa only [Rs,add_zero,hz,zero_mul] using fr s (Pi.single j 1)
#print axioms m2_large_ann_joint_recovery6592135
end
end RectangularH3.Gale
