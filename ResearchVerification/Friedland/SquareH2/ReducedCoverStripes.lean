import ResearchVerification.Friedland.SquareH2.ReducedCoverEnumeration
import Mathlib.Data.List.OfFn

/-! Break the actual active coordinate order into first-long-axis
stripes, each of length at most 2*m. The stripe equalities suffice for
all the original coverage clauses; no massive global enumeration
comparison or reverse table is required. -/
namespace ResearchVerification.Friedland.SquareH2.ReducedCoverStripes
open EvenLiteralCertificate EvenReducedCertificate ReducedCoverEnumeration

def stripe (m k : ℕ) (t : Fin m → ℤ) (j : Fin m) : List ℕ :=
  ((List.ofFn (fun u : Fin (m*2) =>
    cellOrder m ⟨j.val*(m*2)+u.val,by
      have h := Nat.add_lt_add_left u.isLt (j.val*(m*2))
      have H : j.val*(m*2)+(m*2)=(j.val+1)*(m*2) := by rw [Nat.add_mul,Nat.one_mul]
      rw [H] at h
      rw [Nat.mul_assoc]
      exact h.trans_le (Nat.mul_le_mul_right _ j.isLt)⟩)).filter
    (fun q => decide (active k t q))).map (fun q => (rowCode m q).val)

theorem active_codes_stripes (m k : ℕ) (t : Fin m → ℤ) :
    (activeRows m k t).map (fun q => (rowCode m q).val) =
      (List.ofFn (stripe m k t)).flatten := by
  unfold activeRows
  rw [List.ofFn_congr (Nat.mul_assoc m m 2) (fun i => cellOrder m i)]
  rw [List.ofFn_mul,List.filter_flatten,List.map_flatten]
  simp only [List.map_ofFn]; rfl

theorem covers_of_codes {r m : ℕ}
    (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m)
    (h : D.coords.toList =
      (activeRows m D.own.size (slope L D b hr)).map (fun q => (rowCode m q).val)) :
    covers L D b hr hm := by
  let l := activeRows m D.own.size (slope L D b hr)
  have ha : D.coords = (l.map (fun q => (rowCode m q).val)).toArray :=
    Array.eq_toArray.mpr h
  apply covers_of_enumeration L D b hr hm
  change List.ofFn (coordAt D hm) = l
  apply List.ext_getElem
  · rw [List.length_ofFn]
    have H := congrArg List.length h
    simpa only [Array.length_toList,List.length_map] using H
  · intro i hi hj
    rw [List.getElem_ofFn]
    -- Use explicit getElem: the unparenthesized indexed notation here
    -- was parsed as Array.toSubarray by the pinned Lean elaborator.
    have he : D.coords[i]? = some (rowCode m (getElem l i hj)).val := by
      rw [ha,List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem hj]
      rfl
    unfold coordAt
    change (rowCode m).symm ⟨(D.coords[i]?.getD 0)%(2*(m*m)),_⟩=_
    -- Compare finite codes by their natural values first, so rewriting
    -- never changes the dependent bound proof inside a Fin constructor.
    apply (rowCode m).injective
    rw [(rowCode m).apply_symm_apply]
    apply Fin.ext
    change (D.coords[i]?.getD 0)%(2*(m*m)) =
      (rowCode m (getElem l i hj)).val
    rw [he,Option.getD_some,Nat.mod_eq_of_lt (rowCode m (getElem l i hj)).isLt]

#print axioms active_codes_stripes
#print axioms covers_of_codes
end ResearchVerification.Friedland.SquareH2.ReducedCoverStripes
