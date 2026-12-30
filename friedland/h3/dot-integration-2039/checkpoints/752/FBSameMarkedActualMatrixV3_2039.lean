import FBSameMarkedPolynomialsV2_2039
import FBSameMarkedRowEquivV2_2039
import FBSameMarkedGroupAlgebraV3_2039

/- Literal actual normalized source matrix and target/radial entries.
   The normalization is only a true free-coordinate change; all
   actual physical correction labels remain on their real source row. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {a n d:Nat}

def smGroupU (L:SameMarkedLayout a n d):SMFree a→Fin d:=L.group ∘ L.freeLabel

noncomputable def smActualFree (L:SameMarkedLayout a n d) (z:SMVar a n d→ℂ):
    Matrix (SMFree a⊕Fin d) (SMFree a) ℂ:=
  fun row v=>eval z (smX L (smRowEquiv L row) (smTailA L v.1)*
      smY L (smRowEquiv L row) (smOrdB v.2))

noncomputable def smActualRadial (L:SameMarkedLayout a n d) (z:SMVar a n d→ℂ):
    Matrix (SMRad n) (Fin a×Fin 4) ℂ:=(smRadialPoly L).map (MvPolynomial.eval z)
noncomputable def smActualVel (L:SameMarkedLayout a n d) (z:SMVar a n d→ℂ):
    SMCorr a n d→(Fin a×Fin 4)→ℂ:=fun h ab=>eval z (smVelPoly L h ab)

def smSeat (L:SameMarkedLayout a n d):SMCorr a n d→SMFree a⊕Fin d
  | .inl (l,_) =>(smRowEquiv L).symm l
  | .inr (g,_) =>.inr g

theorem smRowGroup_read (L:SameMarkedLayout a n d) (row:SMFree a⊕Fin d):
    smGroupOf (smGroupU L) row=L.group (smRowEquiv L row):=by
  rcases row with u|g
  · rfl
  · change g=L.group (L.base g)
    rw [L.base_group]

theorem smSeatGroup_read (L:SameMarkedLayout a n d) (h:SMCorr a n d):
    smGroupOf (smGroupU L) (smSeat L h)=smCorrGroup L h:=by
  rw [smRowGroup_read]
  rcases h with ⟨l,b⟩|⟨g,i⟩
  · change L.group ((smRowEquiv L) ((smRowEquiv L).symm l))=L.group l
    rw [Equiv.apply_symm_apply]
  · change L.group (L.base g)=g
    exact L.base_group g

theorem smActualFree_normal (L:SameMarkedLayout a n d) (z:SMVar a n d→ℂ):
    smActualFree L z=qrGroupFree2039 (smGroupQ (smGroupU L))*
      (smAfreePoly L).map (MvPolynomial.eval z):=by
  classical
  ext row v
  rcases row with u|g
  · change ((smAfreePoly L).map (MvPolynomial.eval z)) u v=
      ∑w:SMFree a,(if u=w then (1:ℂ) else 0)*((smAfreePoly L).map (MvPolynomial.eval z)) w v
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ ne
      simp [Ne.symm ne]
    · simp
  · let i:=smTailA L v.1
    let b:=smOrdB v.2
    have hi:¬i.val<6:=by
      change ¬6+v.1.val<6
      omega
    have Xbase:eval z (smX L (L.base g) i)=
        -(∑u:SMFree a,if L.group (L.freeLabel u)=g then
          eval z (smX L (L.freeLabel u) i) else 0):=by
      rw [smX_base,if_neg hi,map_sub,map_zero,map_sum,zero_sub]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      by_cases e:L.group (L.freeLabel u)=g
      · rw [if_pos e,if_pos e,smX_free]
      · rw [if_neg e,if_neg e,map_zero]
    change eval z (smX L (L.base g) i*smY L (L.base g) b)=
      ∑u:SMFree a,-(if L.group (L.freeLabel u)=g then (1:ℂ) else 0)*
        eval z (smX L (L.freeLabel u) i*smY L (L.freeLabel u) b)
    rw [map_mul,Xbase,smY,L.base_group,neg_mul,Finset.sum_mul,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases e:L.group (L.freeLabel u)=g
    · simp only [e,if_true,neg_one_mul,map_mul]
      rw [smY,e]
    · simp [e]

/-- The same polynomial generator entries are the actual selected row
    corrections and radial products of the group interpolation lemma. -/
theorem smActualTarget_read (L:SameMarkedLayout a n d) (z:SMVar a n d→ℂ) (g:Fin d):
    (smTargetPoly L g).map (MvPolynomial.eval z)=
      smGroupTarget (smGroupU L) (smSeat L) (smActualRadial L z) (smActualVel L z) g:=by
  classical
  ext ab q
  rcases q with r|h
  · rfl
  · change eval z (if smCorrGroup L h=g then smVelPoly L h ab else 0)=
      if smGroupOf (smGroupU L) (smSeat L h)=g then eval z (smVelPoly L h ab) else 0
    rw [smSeatGroup_read]
    by_cases e:smCorrGroup L h=g
    · rw [if_pos e,if_pos e]
    · rw [if_neg e,if_neg e,map_zero]

#print axioms smRowGroup_read
#print axioms smSeatGroup_read
#print axioms smActualFree_normal
#print axioms smActualTarget_read
end
end RectangularH3.FBOriginalV24
