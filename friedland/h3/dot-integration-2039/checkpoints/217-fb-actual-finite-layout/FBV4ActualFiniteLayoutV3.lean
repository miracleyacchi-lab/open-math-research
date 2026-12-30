import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/- Literal finite layout from the frozen original 19 pair certificate
   roster. These are only exact cardinality and dispatch identities, not
   rank or conjecture checks.  The three formats are the actual V.4 rows. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators

structure V4Block where
  width : Nat
  height : Nat
  marked : Nat
  deriving DecidableEq

def v4a (c:Fin 3):Nat:=if c=2 then 27 else 25
def v4b (c:Fin 3):Nat:=v4a c
def v4c (c:Fin 3):Nat:=if c=0 then 125 else if c=1 then 124 else 154
def v4r (c:Fin 3):Nat:=if c=0 then 452 else if c=1 then 451 else 545

def v4blockCount (c:Fin 3):Nat:=if c=2 then 9 else 7
abbrev V4BlockIndex (c:Fin 3):=Fin (v4blockCount c)

def v4block (c:Fin 3) (j:V4BlockIndex c):V4Block:=
  if j.val<6 then ⟨4,if c=2 then 29 else 28,1⟩
  else ⟨1,if c=0 then 5 else if c=1 then 6 else if j.val=8 then 4 else 3,0⟩

def v4ordinary (c:Fin 3) (j:V4BlockIndex c):Nat:=
  v4a c*(v4block c j).width-(v4block c j).height-(v4block c j).marked

abbrev V4Ordinary (c:Fin 3):=Σj:V4BlockIndex c,Fin (v4ordinary c j)
abbrev V4BCells (c:Fin 3):=Σj:V4BlockIndex c,Fin ((v4block c j).width)

-- Actual sum of physical dimensions and labels: 6 fixed marks in six
-- width4 blocks plus all ordinary product labels, exact E quotient size.
theorem v4_B_card (c:Fin 3):Fintype.card (V4BCells c)=v4b c:=by fin_cases c <;> decide +kernel
theorem v4_ord_card (c:Fin 3):Fintype.card (V4Ordinary c)+6=v4r c:=by fin_cases c <;> decide +kernel
theorem v4_E_sum (c:Fin 3):(∑ j:V4BlockIndex c,(v4block c j).height)=v4a c*v4b c-v4r c:=by fin_cases c <;> decide +kernel

theorem v4_mark_block_count (c:Fin 3):6≤v4blockCount c:=by fin_cases c <;> decide +kernel

def v4markBlock (c:Fin 3):Fin 6↪V4BlockIndex c:=Fin.castLEEmb (v4_mark_block_count c)
theorem v4markBlock_width (c:Fin 3) (i:Fin 6):(v4block c (v4markBlock c i)).width=4:=by
  simp [v4block,v4markBlock,i.isLt]

/-- Actual mark B coordinate in the dependent physical B block: local row
    0 of that genuine width-four block. -/
def v4markB (c:Fin 3):Fin 6↪V4BCells c where
  toFun i:=⟨v4markBlock c i,⟨0,by rw [v4markBlock_width];decide⟩⟩
  inj' :=by intro i j h;exact (v4markBlock c).injective (congrArg Sigma.fst h)

structure V4PairSpec where
  a : Nat
  src : V4Block
  dst : V4Block
  same : Bool
  deriving DecidableEq

/-- Frozen exact ordered-pair roster IDs 0..18 from v24_last3_original.json.
    The chosen actual witnesses remain in their separate proof modules. -/
def v4pairSpec :Fin 19→V4PairSpec:=fun i=>
  match i.val with
  | 0=>⟨25,⟨4,28,1⟩,⟨4,28,1⟩,true⟩
  | 1=>⟨25,⟨4,28,1⟩,⟨4,28,1⟩,false⟩
  | 2=>⟨25,⟨4,28,1⟩,⟨1,5,0⟩,false⟩
  | 3=>⟨25,⟨1,5,0⟩,⟨4,28,1⟩,false⟩
  | 4=>⟨25,⟨1,5,0⟩,⟨1,5,0⟩,true⟩
  | 5=>⟨25,⟨4,28,1⟩,⟨1,6,0⟩,false⟩
  | 6=>⟨25,⟨1,6,0⟩,⟨4,28,1⟩,false⟩
  | 7=>⟨25,⟨1,6,0⟩,⟨1,6,0⟩,true⟩
  | 8=>⟨27,⟨4,29,1⟩,⟨4,29,1⟩,true⟩
  | 9=>⟨27,⟨4,29,1⟩,⟨4,29,1⟩,false⟩
  | 10=>⟨27,⟨4,29,1⟩,⟨1,3,0⟩,false⟩
  | 11=>⟨27,⟨4,29,1⟩,⟨1,4,0⟩,false⟩
  | 12=>⟨27,⟨1,3,0⟩,⟨4,29,1⟩,false⟩
  | 13=>⟨27,⟨1,3,0⟩,⟨1,3,0⟩,true⟩
  | 14=>⟨27,⟨1,3,0⟩,⟨1,3,0⟩,false⟩
  | 15=>⟨27,⟨1,3,0⟩,⟨1,4,0⟩,false⟩
  | 16=>⟨27,⟨1,4,0⟩,⟨4,29,1⟩,false⟩
  | 17=>⟨27,⟨1,4,0⟩,⟨1,3,0⟩,false⟩
  | _=>⟨27,⟨1,4,0⟩,⟨1,4,0⟩,true⟩

def v4orderedPair (c:Fin 3) (i j:V4BlockIndex c):V4PairSpec:=
  ⟨v4a c,v4block c i,v4block c j,decide (i=j)⟩

def v4pairDispatch (c:Fin 3) (i j:V4BlockIndex c):Fin 19:=
  if c=2 then
    if i.val<6 then
      if j.val<6 then if i=j then 8 else 9 else if j.val=8 then 11 else 10
    else if i.val=8 then
      if j.val<6 then 16 else if j.val=8 then 18 else 17
    else if j.val<6 then 12 else if j.val=8 then 15 else if i=j then 13 else 14
  else if i.val<6 then
    if j.val<6 then if i=j then 0 else 1 else if c=0 then 2 else 5
  else if j.val<6 then if c=0 then 3 else 6 else if c=0 then 4 else 7

/-- EXACT all 179 actual ordered pairs (7²+7²+9²) are covered by one of
    those 19 existing local witness shapes, including the true same-block
    flag. This proves only dispatch, NOT local or global rank. -/
theorem v4pair_dispatch_exact (c:Fin 3):
    ∀ i j:V4BlockIndex c,v4pairSpec (v4pairDispatch c i j)=v4orderedPair c i j := by
  fin_cases c <;> decide +kernel

#print axioms v4_B_card
#print axioms v4_ord_card
#print axioms v4_E_sum
#print axioms v4pair_dispatch_exact
end RectangularH3.FBOriginalV24
