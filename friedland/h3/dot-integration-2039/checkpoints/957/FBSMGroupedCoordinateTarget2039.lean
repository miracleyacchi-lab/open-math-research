import FBSameMarkedGroupAlgebraV3_2039
import FBCoordinateReceiverQuotientV3

namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

variable {K U G D E : Type*} [Field K]
variable [Fintype G] [Fintype D] [Fintype E]
variable [DecidableEq G] [DecidableEq D] [DecidableEq E]

theorem smGroupTarget_coordinate_onto2039 (sel:E↪D)
    (groupU:U→G) (seat:G×E→U⊕G) (v:G×E→D→K)
    (hseat:∀h,smGroupOf groupU (seat h)=h.1)
    (hread:∀h e,v h (sel e)=if e=h.2 then 1 else 0):
    letI:Fintype (Unselected sel):=Fintype.ofFinite _
    ∀g:G,Function.Surjective
      (smGroupTarget groupU seat (receiverRadial (K:=K) sel).transpose v g).mulVec:=by
  classical
  let _ :Fintype (Unselected sel):=Fintype.ofFinite _
  intro g t
  let l:G×E→K:=fun h=>if h.1=g then t (sel h.2) else 0
  let w:D→K:=fun d=>∑h:G×E,
    (if smGroupOf groupU (seat h)=g then v h d else 0)*l h
  have hw (e:E):w (sel e)=t (sel e):=by
    change (∑h:G×E,(if smGroupOf groupU (seat h)=g then v h (sel e) else 0)*l h)=_
    rw [Finset.sum_eq_single (g,e)]
    · rw [hseat,if_pos rfl,hread,if_pos rfl]
      simp [l]
    · intro h _ ne
      by_cases hg:h.1=g
      · have he:e≠h.2:=fun eq=>ne (Prod.ext hg eq.symm)
        rw [hseat,if_pos hg,hread,if_neg he,zero_mul]
      · rw [hseat,if_neg hg,zero_mul]
    · simp
  have hker:(receiverSelect (K:=K) sel).mulVec (fun d=>t d-w d)=0:=by
    funext e
    change (receiverSelect (K:=K) sel).mulVec (fun d=>t d-w d) e=0
    rw [receiverSelect_mulVec,hw,sub_self]
  obtain ⟨y,hy⟩:=receiver_coordinate_kernel sel (fun d=>t d-w d) hker
  refine ⟨Sum.elim y l,?_⟩
  funext d
  change (∑h:Unselected sel⊕(G×E),
    smGroupTarget groupU seat (receiverRadial sel).transpose v g d h*Sum.elim y l h)=t d
  rw [Fintype.sum_sum_type]
  change (∑p:Unselected sel,receiverRadial sel d p*y p)+w d=t d
  have hd:=congrFun hy d
  change (∑p:Unselected sel,receiverRadial sel d p*y p)=t d-w d at hd
  rw [hd,sub_add_cancel]

#print axioms smGroupTarget_coordinate_onto2039
end
end RectangularH3.FBOriginalV24
