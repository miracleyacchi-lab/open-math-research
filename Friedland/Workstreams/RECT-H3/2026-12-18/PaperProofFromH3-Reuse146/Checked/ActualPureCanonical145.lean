import ActualDefectSample145

namespace RectangularH3.FortyEight.Mixed
open Module Matrix MvPolynomial Set
noncomputable section

def prefixLabels145 {r p : ℕ} (h : p ≤ r) : Fin p ↪ Fin r := Fin.castLEEmb h

def outsideLabels145 {r p : ℕ} (h : p ≤ r) : Fin (r-p) ↪ Fin r :=
  ⟨fun i => ⟨p+i.val,by have := i.isLt; omega⟩,fun i j he => by
    apply Fin.ext
    have hh := congrArg Fin.val he
    change p+i.val = p+j.val at hh
    omega⟩

theorem actualCanonicalCover145 {r p : ℕ} (h : p ≤ r) :
    Set.range (outsideLabels145 h) = (Set.range (prefixLabels145 h))ᶜ := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩ ⟨k,hk⟩
    have he := congrArg Fin.val hk
    change k.val = p+j.val at he
    have := k.isLt
    omega
  · intro hi
    have hp : p ≤ i.val := by
      by_contra! hh
      apply hi
      exact ⟨⟨i.val,hh⟩,Fin.ext rfl⟩
    exact ⟨⟨i.val-p,by have := i.isLt; omega⟩,Fin.ext (by
      change p+(i.val-p)=i.val
      omega)⟩

#print axioms actualCanonicalCover145
end
end RectangularH3.FortyEight.Mixed
