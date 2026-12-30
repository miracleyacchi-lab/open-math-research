import FBSameMarkedLayout2039

/- The actual ordinary labels split into exactly the real nonbase
   free coordinates and one real group leader. No copied labels. -/
namespace RectangularH3.FBOriginalV24

def smRowEquiv {a n d:Nat} (L:SameMarkedLayout a n d):SMFree a⊕Fin d≃Fin n where
  toFun:=Sum.elim L.freeLabel L.base
  invFun:=fun l=>if l=L.base (L.group l) then .inr (L.group l) else .inl (L.freeOf l)
  left_inv:=by
    rintro (u|g)
    · simp [L.free_nonbase,L.free_left]
    · simp [L.base_group]
  right_inv:=by
    intro l
    by_cases h:l=L.base (L.group l)
    · simp [h,L.base_group]
    · simp [h,L.free_right l h]

theorem smRowEquiv_free {a n d:Nat} (L:SameMarkedLayout a n d) (u:SMFree a):
    smRowEquiv L (.inl u)=L.freeLabel u:=rfl
theorem smRowEquiv_base {a n d:Nat} (L:SameMarkedLayout a n d) (g:Fin d):
    smRowEquiv L (.inr g)=L.base g:=rfl

#print axioms smRowEquiv
#print axioms smRowEquiv_free
#print axioms smRowEquiv_base
end RectangularH3.FBOriginalV24
