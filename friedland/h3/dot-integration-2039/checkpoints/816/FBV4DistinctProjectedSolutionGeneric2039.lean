import FBSameMarkedGroupAlgebraV3_2039

/- Generic block-row sum, avoiding normalization through the large closed
literal finite indices. The matrix entries are hypotheses, so the physical
specialization must supply every actual radial and correction read. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem dp1ProjectedSolutionGeneric2039 {K U G P D H:Type*}
    [Field K] [Fintype U] [Fintype G] [Fintype P] [Fintype D] [Fintype H]
    [DecidableEq G]
    (Q:Matrix G U K) (B:Matrix P D K) (C:H→Matrix (U⊕G) D K)
    (M:Matrix (G×D) ((G×P)⊕H) K)
    (rad:∀g d j p, M (g,d) (.inl (j,p))=if g=j then B p d else 0)
    (corr:∀g d h,M (g,d) (.inr h)=qrGroupSum2039 Q (C h) g d)
    (surj:Function.Surjective M.mulVec):
    ∀ S:Matrix G D K,∃Y:Matrix G P K,∃l:H→K,
       Y*B+qrGroupSum2039 Q (∑ h,l h•C h)=S:=by
  classical
  intro S
  obtain ⟨v,hv⟩:=surj (fun q=>S q.1 q.2)
  let Y:Matrix G P K:=fun g p=>v (.inl (g,p))
  let l:H→K:=fun h=>v (.inr h)
  refine ⟨Y,l,?_⟩
  ext g d
  have eq:(∑ q:((G×P)⊕H), M (g,d) q*v q)=S g d:=congrFun hv (g,d)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at eq
  simp only [rad,corr] at eq
  have hr:(∑ j:G,∑p:P,(if g=j then B p d else 0)*v (.inl (j,p)))=
      ∑ p:P,B p d*v (.inl (g,p)):=by
    rw [Finset.sum_eq_single g]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  rw [hr] at eq
  change (∑ p:P,Y g p*B p d)+qrGroupSum2039 Q (∑ h,l h•C h) g d=S g d
  rw [smGroupSum_coeff]
  have hY:(∑ p:P,Y g p*B p d)=∑ p:P,B p d*v (.inl (g,p)):=by
    apply Finset.sum_congr rfl
    intro p _
    exact mul_comm _ _
  have hl:(∑ h:H,l h*qrGroupSum2039 Q (C h) g d)=
      ∑ h:H,qrGroupSum2039 Q (C h) g d*v (.inr h):=by
    apply Finset.sum_congr rfl
    intro h _
    exact mul_comm _ _
  rw [hY,hl]
  exact eq

#print axioms dp1ProjectedSolutionGeneric2039
end
end RectangularH3.FBOriginalV24
