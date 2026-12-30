import Mathlib.Logic.Equiv.Fin.Basic

/- Actual row-major coordinate maps used by the original local template.
   Constants 3 and 4 are the actual B widths; no arbitrary bijection of
   product cells is substituted. -/
namespace RectangularH3.FBOriginalV24

def smFlat3 (n:Nat):Fin n×Fin 3≃Fin (n*3) where
  toFun ab:=⟨ab.1.val*3+ab.2.val,by have ha:=ab.1.isLt;have hb:=ab.2.isLt;omega⟩
  invFun i:=(⟨i.val/3,by have h:=i.isLt;omega⟩,⟨i.val%3,by omega⟩)
  left_inv :=by
    rintro ⟨a,b⟩
    have hb:=b.isLt
    apply Prod.ext
    · apply Fin.ext
      change (a.val*3+b.val)/3=a.val
      omega
    · apply Fin.ext
      change (a.val*3+b.val)%3=b.val
      omega
  right_inv :=by
    intro i
    apply Fin.ext
    change i.val/3*3+i.val%3=i.val
    omega

def smFlat4 (n:Nat):Fin n×Fin 4≃Fin (n*4) where
  toFun ab:=⟨ab.1.val*4+ab.2.val,by have ha:=ab.1.isLt;have hb:=ab.2.isLt;omega⟩
  invFun i:=(⟨i.val/4,by have h:=i.isLt;omega⟩,⟨i.val%4,by omega⟩)
  left_inv :=by
    rintro ⟨a,b⟩
    have hb:=b.isLt
    apply Prod.ext
    · apply Fin.ext
      change (a.val*4+b.val)/4=a.val
      omega
    · apply Fin.ext
      change (a.val*4+b.val)%4=b.val
      omega
  right_inv :=by
    intro i
    apply Fin.ext
    change i.val/4*4+i.val%4=i.val
    omega

def smRadLabel (n:Nat):Fin n⊕Unit→Fin (n+1)
  | .inl l=>⟨l.val,by have h:=l.isLt;omega⟩
  | .inr _=>⟨n,by omega⟩

#print axioms smFlat3
#print axioms smFlat4
#print axioms smRadLabel
end RectangularH3.FBOriginalV24
