import PairNumbers39

/-! Numeric combination interface. No grid sizes are fixed here, and no
finite solver provides a proof of these cardinality transports. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem high_assembly (a p q l u r s x y : ℕ)
    (d : Fin r) (e : Fin s) (h : x+y=u)
    (hl : Marked (Fin a) (Fin p) (Fin l) (Fin r) (Fin 0) (Fin 0 ⊕ Fin s) (Fin x)
      d (.inr e))
    (hr : Marked (Fin a) (Fin q) (Fin l) (Fin s) (Fin 0) (Fin 0 ⊕ Fin r) (Fin y)
      e (.inr d)) :
    Paired (Fin a) (Fin p ⊕ Fin q) (Fin l) (Fin r ⊕ Fin s) (Fin 0 ⊕ Fin 0)
      (Fin 0) (Fin 0 ⊕ Fin u) (.inl d) (.inr e) := by
  refine pairedC (pair_second_axis d e hl hr) (ec ?_)
  simp [h]

theorem finish_assembly {a p q k l u r s : ℕ}
    (h : Realized (Fin a) (Fin p ⊕ Fin q) (Fin k ⊕ Fin l)
      (Fin u ⊕ (Fin r ⊕ Fin s)) (Fin 0 ⊕ (Fin 0 ⊕ Fin 0))
      (Fin 0 ⊕ Fin 0) (Fin 0)) :
    NatRealized a (p+q) (k+l) (u+(r+s)) 0 0 0 := by
  refine realized_relabel (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) h
  all_goals simp

theorem single_assembly (a p q k l u r s x y : ℕ)
    (d : Fin r) (e : Fin s) (h : x+y=u)
    (hl : Marked (Fin a) (Fin p) (Fin l) (Fin r) (Fin 0) (Fin 0 ⊕ Fin s) (Fin x)
      d (.inr e))
    (hr : Marked (Fin a) (Fin q) (Fin l) (Fin s) (Fin 0) (Fin 0 ⊕ Fin r) (Fin y)
      e (.inr d))
    (hlow : Extra (Fin a) (Fin p ⊕ Fin q) (Fin k) (Fin u) (Fin 0) (Fin 0)
      (Fin 0 ⊕ (Fin r ⊕ Fin s)) (.inr (.inl d)) (.inr (.inr e))) :
    NatRealized a (p+q) (k+l) (u+(r+s)) 0 0 0 :=
  finish_assembly (paired_join (.inl d) (.inr e) (by simp) hlow
    (high_assembly a p q l u r s x y d e h hl hr))

#print axioms high_assembly
#print axioms finish_assembly
#print axioms single_assembly
end
end RectangularH3.Split26.Pair39
