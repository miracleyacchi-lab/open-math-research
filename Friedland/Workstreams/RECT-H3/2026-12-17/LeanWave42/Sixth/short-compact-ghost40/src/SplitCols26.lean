import SplitRaw26

namespace RectangularH3.Split26

variable {I J K L R S A U B V C : Type*}

def rowSplit : Row I J K ⊕ Row I J L ≃ Row I J (K ⊕ L) where
  toFun
    | .inl (i,j,k) => (i,j,.inl k)
    | .inr (i,j,k) => (i,j,.inr k)
  invFun
    | (i,j,.inl k) => .inl (i,j,k)
    | (i,j,.inr k) => .inr (i,j,k)
  left_inv := by rintro (⟨i,j,k⟩|⟨i,j,k⟩) <;> rfl
  right_inv := by rintro ⟨i,j,k|k⟩ <;> rfl

/-- Every real velocity belongs to exactly one supported block. A foreign
owner becomes a third-axis-only label with the very same velocity. -/
def colSplit : Col I J K R A B (C ⊕ S) ⊕ Col I J L S U V (C ⊕ R) ≃
    Col I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C where
  toFun
    | .inl (.inl (r,.inl i)) => .inl (.inl r,.inl i)
    | .inl (.inl (r,.inr (.inl j))) => .inl (.inl r,.inr (.inl j))
    | .inl (.inl (r,.inr (.inr k))) => .inl (.inl r,.inr (.inr (.inl k)))
    | .inl (.inr (.inl (a,i))) => .inr (.inl (.inl a,i))
    | .inl (.inr (.inr (.inl (b,j)))) => .inr (.inr (.inl (.inl b,j)))
    | .inl (.inr (.inr (.inr (.inl c,k)))) => .inr (.inr (.inr (c,.inl k)))
    | .inl (.inr (.inr (.inr (.inr s,k)))) => .inl (.inr s,.inr (.inr (.inl k)))
    | .inr (.inl (s,.inl i)) => .inl (.inr s,.inl i)
    | .inr (.inl (s,.inr (.inl j))) => .inl (.inr s,.inr (.inl j))
    | .inr (.inl (s,.inr (.inr k))) => .inl (.inr s,.inr (.inr (.inr k)))
    | .inr (.inr (.inl (a,i))) => .inr (.inl (.inr a,i))
    | .inr (.inr (.inr (.inl (b,j)))) => .inr (.inr (.inl (.inr b,j)))
    | .inr (.inr (.inr (.inr (.inl c,k)))) => .inr (.inr (.inr (c,.inr k)))
    | .inr (.inr (.inr (.inr (.inr r,k)))) => .inl (.inl r,.inr (.inr (.inr k)))
  invFun
    | .inl (.inl r,.inl i) => .inl (.inl (r,.inl i))
    | .inl (.inl r,.inr (.inl j)) => .inl (.inl (r,.inr (.inl j)))
    | .inl (.inl r,.inr (.inr (.inl k))) => .inl (.inl (r,.inr (.inr k)))
    | .inl (.inl r,.inr (.inr (.inr k))) => .inr (.inr (.inr (.inr (.inr r,k))))
    | .inl (.inr s,.inl i) => .inr (.inl (s,.inl i))
    | .inl (.inr s,.inr (.inl j)) => .inr (.inl (s,.inr (.inl j)))
    | .inl (.inr s,.inr (.inr (.inl k))) => .inl (.inr (.inr (.inr (.inr s,k))))
    | .inl (.inr s,.inr (.inr (.inr k))) => .inr (.inl (s,.inr (.inr k)))
    | .inr (.inl (.inl a,i)) => .inl (.inr (.inl (a,i)))
    | .inr (.inl (.inr a,i)) => .inr (.inr (.inl (a,i)))
    | .inr (.inr (.inl (.inl b,j))) => .inl (.inr (.inr (.inl (b,j))))
    | .inr (.inr (.inl (.inr b,j))) => .inr (.inr (.inr (.inl (b,j))))
    | .inr (.inr (.inr (c,.inl k))) => .inl (.inr (.inr (.inr (.inl c,k))))
    | .inr (.inr (.inr (c,.inr k))) => .inr (.inr (.inr (.inr (.inl c,k))))
  left_inv := by
    rintro ((⟨r,i|j|k⟩|⟨a,i⟩|⟨b,j⟩|⟨c|s,k⟩)|(⟨s,i|j|k⟩|⟨a,i⟩|⟨b,j⟩|⟨c|r,k⟩)) <;> rfl
  right_inv := by
    rintro (⟨r|s,i|j|k|k⟩|⟨a|a,i⟩|⟨b|b,j⟩|⟨c,k|k⟩) <;> rfl

end RectangularH3.Split26
