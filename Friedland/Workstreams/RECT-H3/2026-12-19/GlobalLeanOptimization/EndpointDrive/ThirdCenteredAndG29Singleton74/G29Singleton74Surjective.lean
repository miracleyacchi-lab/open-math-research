import G29Singleton74Rows

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section

abbrev Idx74 := WideBlockIndex classify (37 : Fin 38) 25 47

def cell74 (p : Idx74) : Fin 1175 := ⟨p.1.val*47+p.2.1.val,by
  have := p.1.isLt
  have := p.2.1.isLt
  omega⟩

theorem third74 (p : Idx74) : p.2.2.val = (74 : Fin 75) := by
  apply Fin.ext
  have h := congrArg Fin.val p.2.2.property
  change p.2.2.val.val / 2 = 37 at h
  have := p.2.2.val.isLt
  omega

def point74 (i : Fin 1175) : Idx74 := (coordX i, coordY i, ⟨74,rfl⟩)

theorem point_cell74 (p : Idx74) : point74 (cell74 p) = p := by
  rcases p with ⟨u,v,k⟩
  apply Prod.ext
  · apply Fin.ext
    change (u.val*47+v.val)/47=u.val
    have := v.isLt
    omega
  · apply Prod.ext
    · apply Fin.ext
      change (u.val*47+v.val)%47=v.val
      have := v.isLt
      omega
    · apply Subtype.ext
      exact (third74 (u,v,k)).symm

theorem cell74_eq_iff (p : Idx74) (i : Fin 1175) :
    i = cell74 p ↔ coordX i=p.1 ∧ coordY i=p.2.1 := by
  constructor
  · intro h
    rw [h]
    exact ⟨congrArg Prod.fst (point_cell74 p),congrArg (fun x => x.2.1) (point_cell74 p)⟩
  · rintro ⟨hx,hy⟩
    apply Fin.ext
    have h₁ := congrArg Fin.val hx
    have h₂ := congrArg Fin.val hy
    change i.val/47=p.1.val at h₁
    change i.val%47=p.2.1.val at h₂
    change i.val=p.1.val*47+p.2.1.val
    omega

theorem entry74 (p : Idx74) (j : Fin 1175) :
    wideBlock classify (37 : Fin 38) rows74 x74 y74 p j = if j=cell74 p then 1 else 0 := by
  change valAt x74 (keyX j) p.1 * (valAt y74 (keyY j) p.2.1 * axis 74 p.2.2.val) = _
  rw [factorX,factorY,third74]
  by_cases hx : coordX j=p.1 <;> by_cases hy : coordY j=p.2.1 <;> simp [axis,hx,hy,cell74_eq_iff]

theorem block74_surjective :
    Function.Surjective (wideBlock classify (37 : Fin 38) rows74 x74 y74).mulVec := by
  classical
  intro g
  refine ⟨fun j => g (point74 j),?_⟩
  funext p
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [entry74,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,point_cell74]

#print axioms block74_surjective
end
end RectangularH3.External.G29
