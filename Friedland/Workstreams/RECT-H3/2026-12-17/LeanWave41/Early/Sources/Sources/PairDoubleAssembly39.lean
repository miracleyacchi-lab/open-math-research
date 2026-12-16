import PairAssembly39
import PairDoubleTop39

namespace RectangularH3.Split26.Pair39
theorem double_assembly (a p q k l u r s x y : ℕ)
    (d : Fin r) (e : Fin s) (h : x+y=u)
    (hl : Marked (Fin a) (Fin p) (Fin l) (Fin r) (Fin 0) (Fin 0 ⊕ Fin s) (Fin x)
      d (.inr e))
    (hr : Marked (Fin a) (Fin q) (Fin l) (Fin s) (Fin 0) (Fin 0 ⊕ Fin r) (Fin y)
      e (.inr d))
    (hlow : Double (Fin a) (Fin p ⊕ Fin q) (Fin k) (Fin u) (Fin 0) (Fin 0)
      (Fin 0 ⊕ (Fin r ⊕ Fin s)) (.inr (.inl d)) (.inr (.inr e))) :
    NatRealized a (p+q) (k+l) (u+(r+s)) 0 0 0 :=
  finish_assembly (paired_double_join (.inl d) (.inr e) (by simp) hlow
    (high_assembly a p q l u r s x y d e h hl hr))

#print axioms double_assembly
end RectangularH3.Split26.Pair39
