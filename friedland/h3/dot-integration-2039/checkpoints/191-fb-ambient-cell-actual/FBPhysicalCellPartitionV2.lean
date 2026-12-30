import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.CardEmbedding

/- Literal original V.4 cell partition, independent of the proof-only
   selected raw aliases. PhysicalRecord is definitionally the same sum
   as the recovered `HighRealRows2227`; shared crossings are OFF-diagonal,
   the actual diagonal cells are fixed marks, and the rest is true free. -/
namespace RectangularH3.FBOriginalV24
variable {K R B A D:Type*} [DecidableEq K]

abbrev PhysicalOff (K:Type*) := {ij:K×K // ij.1≠ij.2}
abbrev PhysicalRecord (K R B:Type*) := (K×B)⊕((R×K)⊕PhysicalOff K)
abbrev PhysicalPrivate (K R B:Type*) := (K×B)⊕(R×K)
abbrev PhysicalCellSet (K R B:Type*) := K⊕(PhysicalRecord K R B⊕(R×B))

/-- Private rows as their literal actual record labels; all shared cells
    remain outside the range, as required by the physical direction bank. -/
def physicalPrivateRecord : PhysicalPrivate K R B↪PhysicalRecord K R B where
  toFun:=Sum.elim Sum.inl (fun r=>Sum.inr (Sum.inl r))
  inj' := by rintro (x|x) (y|y) h <;> cases h <;> rfl

def physicalPrivateOwner : PhysicalPrivate K R B→K := Sum.elim Prod.fst Prod.snd

/-- The exact four Cartesian marked/unmarked coordinate cases, with the
    marked/marked case split into genuine diagonal vs shared offdiagonal. -/
def physicalCellCore : PhysicalCellSet K R B≃(K⊕R)×(K⊕B) where
  toFun p:=match p with
    | .inl k=>(.inl k,.inl k)
    | .inr (.inl (.inl kb))=>(.inl kb.1,.inr kb.2)
    | .inr (.inl (.inr (.inl rk)))=>(.inr rk.1,.inl rk.2)
    | .inr (.inl (.inr (.inr ij)))=>(.inl ij.val.1,.inl ij.val.2)
    | .inr (.inr rb)=>(.inr rb.1,.inr rb.2)
  invFun ab:=match ab with
    | (.inl i,.inl j)=>if h:i=j then .inl i else .inr (.inl (.inr (.inr ⟨(i,j),h⟩)))
    | (.inl i,.inr b)=>.inr (.inl (.inl (i,b)))
    | (.inr r,.inl i)=>.inr (.inl (.inr (.inl (r,i))))
    | (.inr r,.inr b)=>.inr (.inr (r,b))
  left_inv :=by
    rintro (k|((kb|(rk|ij))|rb))
    · simp
    · rfl
    · rfl
    · rcases ij with ⟨⟨i,j⟩,h⟩
      simp [h]
    · rfl
  right_inv :=by
    rintro ⟨i|r,j|b⟩
    · by_cases h:i=j
      · subst j;simp
      · simp [h]
    · rfl
    · rfl
    · rfl

/-- Reinsert the actual original A and B axes, not a fictitious fused
    factor. The result partitions every actual Cartesian product cell. -/
def physicalCellEquiv (a:K⊕R≃A) (b:K⊕B≃D) : PhysicalCellSet K R B≃A×D :=
  physicalCellCore.trans (a.prodCongr b)

def physicalFixedCell (a:K⊕R≃A) (b:K⊕B≃D) (i:K):A×D :=physicalCellEquiv a b (.inl i)
def physicalRecordCell (a:K⊕R≃A) (b:K⊕B≃D) (j:PhysicalRecord K R B):A×D :=physicalCellEquiv a b (.inr (.inl j))
def physicalFreeCell (a:K⊕R≃A) (b:K⊕B≃D) (j:R×B):A×D :=physicalCellEquiv a b (.inr (.inr j))
def physicalPrivateCell (a:K⊕R≃A) (b:K⊕B≃D) (j:PhysicalPrivate K R B):A×D :=
  physicalRecordCell a b (physicalPrivateRecord j)

/-- Direct exact record owner arm reading, in the genuine basis coordinate
    chart. Shared offdiagonal cells are separately the literal x_i*y_j. -/
theorem physicalPrivateCell_read (a:K⊕R≃A) (b:K⊕B≃D) :
    (∀ (i:K) (j:B),physicalPrivateCell a b (.inl (i,j))=(a (.inl i),b (.inr j))) ∧
    (∀ (j:R) (i:K),physicalPrivateCell a b (.inr (j,i))=(a (.inr j),b (.inl i))) := by
  exact ⟨fun _ _=>rfl,fun _ _=>rfl⟩

#print axioms physicalCellCore
#print axioms physicalCellEquiv
#print axioms physicalPrivateRecord
#print axioms physicalPrivateCell_read
end RectangularH3.FBOriginalV24
