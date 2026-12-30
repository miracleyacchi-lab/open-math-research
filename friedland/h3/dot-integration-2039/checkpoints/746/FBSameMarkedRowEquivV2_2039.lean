import FBSameMarkedLayout2039

/- The actual ordinary labels split into exactly the real nonbase
   free coordinates and one real group leader. No copied labels. -/
namespace RectangularH3.FBOriginalV24

def smRowEquiv {a n d:Nat} (L:SameMarkedLayout a n d):SMFree a⊕Fin d≃Fin n where
  toFun:=Sum.elim L.freeLabel L.base
  invFun:=fun l=>if l=L.base (L.group l) then .inr (L.group l) else .inl (L.freeOf l)
  left_inv:=by
    rintro (u|g)
    · change (if L.freeLabel u=L.base (L.group (L.freeLabel u))
        then Sum.inr (L.group (L.freeLabel u)) else Sum.inl (L.freeOf (L.freeLabel u)))=.inl u
      rw [if_neg (L.free_nonbase u),L.free_left]
    · change (if L.base g=L.base (L.group (L.base g))
        then Sum.inr (L.group (L.base g)) else Sum.inl (L.freeOf (L.base g)))=.inr g
      rw [L.base_group,if_pos rfl]
  right_inv:=by
    intro l
    by_cases h:l=L.base (L.group l)
    · change Sum.elim L.freeLabel L.base (if l=L.base (L.group l)
        then .inr (L.group l) else .inl (L.freeOf l))=l
      rw [if_pos h]
      exact h.symm
    · change Sum.elim L.freeLabel L.base (if l=L.base (L.group l)
        then .inr (L.group l) else .inl (L.freeOf l))=l
      rw [if_neg h]
      exact L.free_right l h

theorem smRowEquiv_free {a n d:Nat} (L:SameMarkedLayout a n d) (u:SMFree a):
    smRowEquiv L (.inl u)=L.freeLabel u:=rfl
theorem smRowEquiv_base {a n d:Nat} (L:SameMarkedLayout a n d) (g:Fin d):
    smRowEquiv L (.inr g)=L.base g:=rfl

#print axioms smRowEquiv
#print axioms smRowEquiv_free
#print axioms smRowEquiv_base
end RectangularH3.FBOriginalV24
