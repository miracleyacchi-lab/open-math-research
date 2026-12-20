import G29FrozenRow34Bridge

namespace RectangularH3.External.G29
noncomputable section
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

structure Row34Certificate (base width : Nat) where
  fits : base+width ≤ 1103
  upper : Fin width → Nat
  equality : ∀ j : Fin width,
    (ordinaryMatrix01 0).submatrix (pivotRowPerm01 0) Fin.castSucc 34
      ⟨base+j.val, by omega⟩ =
    ∑ k, (row34FullL k : F01)*(row34FullU upper k j : F01)

def Row34Certificate.join {b m n : Nat} (A : Row34Certificate b m)
    (B : Row34Certificate (b+m) n) : Row34Certificate b (m+n) := by
  let t (j : Fin (m+n)) := if h : j.val < m then A.upper ⟨j.val,h⟩
    else B.upper ⟨j.val-m, by omega⟩
  refine ⟨by have := B.fits; omega, t, ?_⟩
  intro j
  by_cases h : j.val < m
  · have hdata : t j = A.upper ⟨j.val,h⟩ := dif_pos h
    simpa only [row34FullU, hdata] using A.equality ⟨j.val,h⟩
  · have hdata : t j = B.upper ⟨j.val-m, by omega⟩ := dif_neg h
    have hcol : (⟨b+m+(j.val-m),by have := B.fits; omega⟩ : Fin 1103) =
        ⟨b+j.val,by have := B.fits; omega⟩ := by
      apply Fin.ext
      change b+m+(j.val-m) = b+j.val
      omega
    have hb := B.equality ⟨j.val-m,by omega⟩
    rw [hcol] at hb
    simpa only [row34FullU, hdata] using hb

#print axioms Row34Certificate.join
end
end RectangularH3.External.G29
