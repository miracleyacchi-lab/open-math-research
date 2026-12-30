import FAR5PhysicalRadialArmRows2039
import FAR5LiteralBlockIndicesV32039
import Mathlib.Data.Fin.Tuple.Basic

namespace FACombo.R5

/-- Literal bounded index map with an inverse-read certificate.
Verification is linear in the selected original labels, not quadratic
pairwise injectivity. The inverse can be arbitrary off the image. -/
structure IndexEmbeddingData2039 where
  forward : Array Nat
  backward : Array Nat

namespace IndexEmbeddingData2039
variable (D:IndexEmbeddingData2039) (m n:Nat)
def valid : Prop :=
  (∀i:Fin m,D.forward[i.val]!<n) ∧
  (∀i:Fin m,D.backward[D.forward[i.val]!]! = i.val)
instance : Decidable (D.valid m n) := by unfold valid;infer_instance

def embedding (h:D.valid m n) : Fin m↪Fin n where
  toFun i:=⟨D.forward[i.val]!,h.1 i⟩
  inj' := by
    intro i j he
    have h' : D.forward[i.val]! = D.forward[j.val]! := by
      exact congrArg Fin.val he
    -- use literal inverse labels, no injectivity oracle
    apply Fin.ext
    exact (h.2 i).symm.trans ((congrArg (fun z:Nat=>D.backward[z]!) h').trans (h.2 j))

/-- Full two-way finite literal inverse for actual cell/pivot
permutations. No classical choice in the generated inverse map. -/
def equivValid : Prop :=
  D.valid m n ∧ (∀j:Fin n,D.backward[j.val]!<m) ∧
    (∀j:Fin n,D.forward[D.backward[j.val]!]! = j.val)
instance : Decidable (D.equivValid m n) := by unfold equivValid;infer_instance

def equiv (h:D.equivValid m n) : Fin m≃Fin n where
  toFun i:=D.embedding m n h.1 i
  invFun j:=⟨D.backward[j.val]!,h.2.1 j⟩
  left_inv i:=Fin.ext (h.1.2 i)
  right_inv j:=Fin.ext (h.2.2 j)

theorem equivRead (h:D.equivValid m n) (i:Fin m) :
    (D.equiv m n h i).val=D.forward[i.val]! := rfl

def sumEquiv {u v:Nat} (h:D.equivValid (u+v) n) : Fin u⊕Fin v≃Fin n :=
  finSumFinEquiv.trans (D.equiv (u+v) n h)

/-- Literal paper/c++ cell order uses [j,i] (B-coordinate first).
The full allowed/excluded forward and backward array produces the
actual Cell equivalence, including all exterior coordinate marks. -/
def cellEquiv {W out a b:Nat} (ha:0<a) (h:D.equivValid (W+out) (b*a)) :
    Fin W⊕Fin out≃Cell a b :=
  (D.sumEquiv (n:=b*a) h).trans (blockEquiv b a ha).symm

#print axioms embedding
#print axioms equiv
#print axioms cellEquiv
end IndexEmbeddingData2039

/-- Literal complete stage-pivot table with finite two-way inverse
from original scalar columns to actual stage/local labels. Every
original scalar column occurs exactly once. -/
structure StagePivotIndexData2039 where
  forward : Array (Array Nat)
  inverseStage : Array Nat
  inverseLocal : Array Nat

namespace StagePivotIndexData2039
variable (D:StagePivotIndexData2039) (T n:Nat) (count:Fin T→Nat)

def f (t:Fin T) (j:Fin (count t)) : Nat := (D.forward[t.val]!)[j.val]!
/-- Direct inverse local-coordinate bound: one actual inverse read
per original scalar column, not a universal test against every new
pivot label. -/
def inverseLocalOK (v:Fin n) : Prop :=
  if hs:D.inverseStage[v.val]!<T then
    D.inverseLocal[v.val]!<count ⟨D.inverseStage[v.val]!,hs⟩
  else False

instance (v:Fin n) : Decidable (D.inverseLocalOK T n count v) := by
  unfold inverseLocalOK
  infer_instance

def valid : Prop :=
  (∀t:Fin T,∀j:Fin (count t),D.f T count t j<n) ∧
  (∀v:Fin n,D.inverseStage[v.val]!<T) ∧
  (∀v:Fin n,D.inverseLocalOK T n count v) ∧
  (∀t:Fin T,∀j:Fin (count t),D.inverseStage[D.f T count t j]! = t.val ∧
    D.inverseLocal[D.f T count t j]! = j.val) ∧
  (∀v:Fin n,(D.forward[D.inverseStage[v.val]!]!)[D.inverseLocal[v.val]!]! = v.val)
instance : Decidable (D.valid T n count) := by unfold valid;infer_instance

/-- Decode the exact bounded reverse index from its single direct
dependent bound, avoiding any O(n×all pivot labels) check. -/
theorem localBound (h:D.valid T n count) (v:Fin n) :
    D.inverseLocal[v.val]!<count ⟨D.inverseStage[v.val]!,h.2.1 v⟩ := by
  have he:=h.2.2.1 v
  unfold inverseLocalOK at he
  rw [dif_pos (h.2.1 v)] at he
  exact he

private theorem sigmaFinExt2039 {I:Type*} (count:I→Nat)
    (x y:Σt:I,Fin (count t)) (h1:x.1=y.1) (h2:x.2.val=y.2.val) : x=y := by
  rcases x with ⟨u,i⟩
  rcases y with ⟨v,j⟩
  change u=v at h1
  subst v
  exact congrArg (fun z:Fin (count u)=> (⟨u,z⟩ : Σt:I,Fin (count t))) (Fin.ext h2)

/-- The literal checked inverse gives the required actual stage-pivot
equivalence. No unverified card equality or chosen matching. -/
def equiv (h:D.valid T n count) : (Σt:Fin T,Fin (count t))≃Fin n where
  toFun z:=⟨D.f T count z.1 z.2,h.1 z.1 z.2⟩
  invFun v:=
    let t:Fin T:=⟨D.inverseStage[v.val]!,h.2.1 v⟩
    ⟨t,⟨D.inverseLocal[v.val]!,D.localBound T n count h v⟩⟩
  left_inv := by
    rintro ⟨t,j⟩
    have he:=h.2.2.2.1 t j
    apply sigmaFinExt2039 count
    · exact Fin.ext he.1
    · exact he.2
  right_inv := by
    intro v
    exact Fin.ext (h.2.2.2.2 v)

#print axioms equiv
end StagePivotIndexData2039
end FACombo.R5
