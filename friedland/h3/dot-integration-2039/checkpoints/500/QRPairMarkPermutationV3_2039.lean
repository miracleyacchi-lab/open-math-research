import QRBlockLayoutLabelsV4_2039
import Mathlib.Logic.Equiv.Basic

/- Standardized prior QR bank uses source marked row 0 and distinct
   receiver marked row 1. Conjugate by a permutation of the ACTUAL k
   marked owner rows only, preserving all genuine bottom-free rows.
   Same-block source and target use precisely the same owner row 0. -/
namespace RectangularH3.FAOriginalQR2039
noncomputable section
variable {k u:ℕ}

def qrMarkZero2039 (hk:2≤k):Fin k:=⟨0,by omega⟩
def qrMarkOne2039 (hk:2≤k):Fin k:=⟨1,by omega⟩

theorem qrMark01_ne2039 (hk:2≤k):qrMarkZero2039 hk≠qrMarkOne2039 hk:=by
  intro h
  have eq:=congrArg Fin.val h
  simp [qrMarkZero2039,qrMarkOne2039] at eq

def qrPairMarkPerm2039 (hk:2≤k) : QRBlock k u→QRBlock k u→Equiv.Perm (Fin k)
  | .inl i,.inl j =>
    if i=j then Equiv.swap (qrMarkZero2039 hk) i
    else
      let f:=Equiv.swap (qrMarkZero2039 hk) i
      (Equiv.swap (qrMarkOne2039 hk) (f j)).trans f
  | .inl i,.inr _=>Equiv.swap (qrMarkZero2039 hk) i
  | .inr _,.inl j=>Equiv.swap (qrMarkOne2039 hk) j
  | .inr _,.inr _=>Equiv.refl _

theorem qrPairPermSrc2039 (hk:2≤k) (i:Fin k) (j:QRBlock k u):
    qrPairMarkPerm2039 hk (.inl i) j (qrMarkZero2039 hk)=i := by
  rcases j with j|j
  · by_cases h:i=j
    · simp [qrPairMarkPerm2039,h]
    · let f:=Equiv.swap (qrMarkZero2039 hk) i
      have f0:f (qrMarkZero2039 hk)=i:=Equiv.swap_apply_left _ _
      have h0:qrMarkZero2039 hk≠f j:=by
        intro eq
        have invol:=Equiv.swap_apply_self (qrMarkZero2039 hk) i j
        have eq':f (qrMarkZero2039 hk)=j:=by
          rw [eq]; exact invol
        exact h (f0.symm.trans eq')
      simp only [qrPairMarkPerm2039,if_neg h,Equiv.trans_apply]
      change f (Equiv.swap (qrMarkOne2039 hk) (f j) (qrMarkZero2039 hk))=i
      rw [Equiv.swap_apply_of_ne_of_ne (qrMark01_ne2039 hk) h0,f0]
  · simp [qrPairMarkPerm2039]

theorem qrPairPermDstSame2039 (hk:2≤k) (j:Fin k):
    qrPairMarkPerm2039 (u:=u) hk (.inl j) (.inl j) (qrMarkZero2039 hk)=j :=
  qrPairPermSrc2039 (u:=u) hk j (.inl j)

theorem qrPairPermDstDistinct2039 (hk:2≤k) (i:QRBlock k u) (j:Fin k)
    (ne:i≠Sum.inl j):
    qrPairMarkPerm2039 hk i (.inl j) (qrMarkOne2039 hk)=j := by
  rcases i with i|i
  · have h:i≠j:=fun e=>ne (congrArg Sum.inl e)
    simp [qrPairMarkPerm2039,h,Equiv.swap_apply_self]
  · simp [qrPairMarkPerm2039]

#print axioms qrPairPermSrc2039
#print axioms qrPairPermDstSame2039
#print axioms qrPairPermDstDistinct2039
end
end RectangularH3.FAOriginalQR2039
