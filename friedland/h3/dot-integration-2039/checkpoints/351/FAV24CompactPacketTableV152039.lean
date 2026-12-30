import FAV24RawOwnerDataV152039

namespace RectangularH3.FA2039S
namespace CompactPacketTable2039

/-- One original §7.34 arithmetic donor record: pure main A groups,
pure main B groups, and at most one ordinary mixed main/tail packet.
This mixed packet is NOT the separate d=1 §7.80 relation mechanism. -/
structure Donor where
  d : ℕ
  M : ℕ
  A : Array ℕ
  B : Array ℕ
  p : ℕ
  q : ℕ
  bits : ℕ
  deriving Inhabited

def Donor.ng (D : Donor) : ℕ := D.A.size+D.B.size+(if D.p=0 then 0 else 1)
def Donor.k (D : Donor) (j : Fin D.ng) : ℕ :=
  if j.val<D.A.size then D.A[j.val]!
  else if j.val-D.A.size<D.B.size then D.B[j.val-D.A.size]!
  else D.p-D.q
def Donor.tail (D : Donor) (j : Fin D.ng) : ℕ :=
  if j.val<D.A.size+D.B.size then 0 else D.q
def Donor.mask (D : Donor) (j : Fin D.ng) : ℕ :=
  if j.val<D.A.size then 0
  else if j.val-D.A.size<D.B.size then 2^D.d-1
  else D.bits

/-- Compact table row indexed into the existing unique donor records.
All physical destinations in this h=2,s=2 family are the original
cyclic i+2 and i+3. No arbitrary geometric data is decoded. -/
structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  ownerIndex : Array ℕ
  maxArm : Array ℕ
  deriving Inhabited

def Row.donor (T : Array Donor) (F : Row) (i : Fin F.a) : Donor :=
  T[F.ownerIndex[i.val]!]!

def shift {a : ℕ} (i : Fin a) (j : ℕ) : Fin a :=
  ⟨(i.val+j)%a,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def Row.raw (T : Array Donor) (F : Row) : RawOwnerData2039 F.a F.b F.r where
  M:=fun i=>(F.donor T i).M
  d:=fun i=>(F.donor T i).d
  ng:=fun i=>(F.donor T i).ng
  k:=fun i j=>(F.donor T i).k j
  q:=fun i j=>(F.donor T i).tail j
  sendA:=fun i _=>shift i 2
  sendB:=fun i _=>shift i 3
  bits:=fun i j=>(F.donor T i).mask j

def Row.valid (T : Array Donor) (F : Row) : Prop :=
  F.ownerIndex.size=F.a ∧ F.maxArm.size=F.a ∧
  (∀i:Fin F.a,F.ownerIndex[i.val]!<T.size ∧
      (F.donor T i).q≤(F.donor T i).p) ∧
  if h:(F.raw T).ownerOK then
    ((F.raw T).toPlan h).numericOK F.c (fun g=>F.maxArm[g.val]!)
  else False

instance (T : Array Donor) (F : Row) : Decidable (F.valid T) := by
  unfold Row.valid
  infer_instance

/-- A checked finite row consumes the ONE true ordinary V24 uniform
physical proof; no numerical rank or direct matrix is a field of Row. -/
theorem grid_of_row (T : Array Donor) (F : Row) (ok : F.valid T) :
    GridSpan F.a F.b F.c F.r := by
  obtain ⟨_,_,_,h⟩ := ok
  split at h
  · rename_i owner
    exact (F.raw T).grid_of_raw_data F.c (fun g=>F.maxArm[g.val]!) owner h
  · exact False.elim h

end CompactPacketTable2039
#print axioms CompactPacketTable2039.grid_of_row
end RectangularH3.FA2039S
