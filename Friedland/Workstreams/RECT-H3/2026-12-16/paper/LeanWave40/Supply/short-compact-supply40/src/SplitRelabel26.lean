import MatrixBlock26
import SplitRaw26

namespace RectangularH3.Split26
set_option linter.unusedSimpArgs false
open Equiv

variable {I J K R A B C I' J' K' R' A' B' C' : Type*}

def parRelabel (i : I ≃ I') (j : J ≃ J') (k : K ≃ K')
    (r : R ≃ R') (a : A ≃ A') (b : B ≃ B') (c : C ≃ C') :
    Par I J K R A B C ≃ Par I' J' K' R' A' B' C' :=
  sumCongr (prodCongr (sumCongr r (sumCongr b c)) i)
    (sumCongr (prodCongr (sumCongr r (sumCongr a c)) j)
      (prodCongr (sumCongr r (sumCongr a b)) k))

def colRelabel (i : I ≃ I') (j : J ≃ J') (k : K ≃ K')
    (r : R ≃ R') (a : A ≃ A') (b : B ≃ B') (c : C ≃ C') :
    Col I J K R A B C ≃ Col I' J' K' R' A' B' C' :=
  sumCongr (prodCongr r (sumCongr i (sumCongr j k)))
    (sumCongr (prodCongr a i) (sumCongr (prodCongr b j) (prodCongr c k)))

def parAB : Par J I K R B A C → Par I J K R A B C
  | .inl t => .inr (.inl t)
  | .inr (.inl t) => .inl t
  | .inr (.inr (t,v)) => .inr (.inr (sumCongr (Equiv.refl R) (sumComm B A) t,v))

def colAB : Col J I K R B A C ≃ Col I J K R A B C where
  toFun
    | .inl (r,.inl j) => .inl (r,.inr (.inl j))
    | .inl (r,.inr (.inl i)) => .inl (r,.inl i)
    | .inl (r,.inr (.inr k)) => .inl (r,.inr (.inr k))
    | .inr (.inl (b,j)) => .inr (.inr (.inl (b,j)))
    | .inr (.inr (.inl (a,i))) => .inr (.inl (a,i))
    | .inr (.inr (.inr (c,k))) => .inr (.inr (.inr (c,k)))
  invFun
    | .inl (r,.inl i) => .inl (r,.inr (.inl i))
    | .inl (r,.inr (.inl j)) => .inl (r,.inl j)
    | .inl (r,.inr (.inr k)) => .inl (r,.inr (.inr k))
    | .inr (.inl (a,i)) => .inr (.inr (.inl (a,i)))
    | .inr (.inr (.inl (b,j))) => .inr (.inl (b,j))
    | .inr (.inr (.inr (c,k))) => .inr (.inr (.inr (c,k)))
  left_inv := by rintro (⟨r,i|j|k⟩|⟨a,i⟩|⟨b,j⟩|⟨c,k⟩) <;> rfl
  right_inv := by rintro (⟨r,i|j|k⟩|⟨a,i⟩|⟨b,j⟩|⟨c,k⟩) <;> rfl

def rowAB : Row J I K ≃ Row I J K where
  toFun := fun (j,i,k) => (i,j,k)
  invFun := fun (i,j,k) => (j,i,k)
  left_inv := by rintro ⟨j,i,k⟩; rfl
  right_inv := by rintro ⟨i,j,k⟩; rfl

def parBC : Par I K J R A C B → Par I J K R A B C
  | .inl (t,i) => .inl (sumCongr (Equiv.refl R) (sumComm C B) t,i)
  | .inr (.inl t) => .inr (.inr t)
  | .inr (.inr t) => .inr (.inl t)

def colBC : Col I K J R A C B ≃ Col I J K R A B C :=
  sumCongr
    (prodCongr (Equiv.refl R) (sumCongr (Equiv.refl I) (sumComm K J)))
    (sumCongr (Equiv.refl (A × I)) (sumComm (C × K) (B × J)))

def rowBC : Row I K J ≃ Row I J K := prodCongr (Equiv.refl I) (prodComm K J)

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C]

theorem realized_ab (h : Realized I J K R A B C) : Realized J I K R B A C := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p ∘ parAB, reindex_surj rowAB colAB _ _ hp ?_⟩
  rintro ⟨j,i,k⟩ (⟨r,u|v|w⟩|⟨b,v⟩|⟨a,u⟩|⟨c,w⟩) <;>
    simp [rowAB,colAB,parAB,matrix,x,y,z,mul_comm]

theorem realized_bc (h : Realized I J K R A B C) : Realized I K J R A C B := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p ∘ parBC, reindex_surj rowBC colBC _ _ hp ?_⟩
  rintro ⟨i,k,j⟩ (⟨r,u|v|w⟩|⟨a,u⟩|⟨c,w⟩|⟨b,v⟩) <;>
    simp [rowBC,colBC,parBC,matrix,x,y,z,mul_comm]

variable [DecidableEq I'] [DecidableEq J'] [DecidableEq K']
  [Fintype I'] [Fintype J'] [Fintype K'] [Fintype R'] [Fintype A'] [Fintype B'] [Fintype C']

theorem realized_relabel
    (i : I ≃ I') (j : J ≃ J') (k : K ≃ K')
    (r : R ≃ R') (a : A ≃ A') (b : B ≃ B') (c : C ≃ C')
    (h : Realized I' J' K' R' A' B' C') : Realized I J K R A B C := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p ∘ parRelabel i j k r a b c,
    reindex_surj (prodCongr i (prodCongr j k)) (colRelabel i j k r a b c) _ _ hp ?_⟩
  rintro ⟨u,v,w⟩ (⟨t,u'|v'|w'⟩|⟨t,u'⟩|⟨t,v'⟩|⟨t,w'⟩) <;>
    simp [matrix,x,y,z,parRelabel,colRelabel]

#print axioms realized_ab
#print axioms realized_bc
#print axioms realized_relabel
end RectangularH3.Split26
