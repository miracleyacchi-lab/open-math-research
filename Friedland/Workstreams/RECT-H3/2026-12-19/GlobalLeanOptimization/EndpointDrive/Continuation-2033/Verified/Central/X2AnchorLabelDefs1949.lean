import X2PairBanksReadback0134
namespace RectangularH3.X2
variable {A B C : Type*}
def anchorPos1858 : (A ⊕ B) ↪ PairLabels0134 A B C where
  toFun := Sum.elim (fun a => .inl (.inl a)) (fun b => .inr (.inl b))
  inj' := by
    intro x y h
    rcases x with (x|x) <;> rcases y with (y|y)
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
def anchorNeg1858 (q : A ⊕ C) : A ⊕ B → PairLabels0134 A B C :=
  Sum.elim (fun a => .inl (.inr a)) (fun _ => Sum.elim (fun a => .inl (.inr a)) (fun c => .inr (.inr c)) q)
#print axioms anchorPos1858
#print axioms anchorNeg1858
end RectangularH3.X2
