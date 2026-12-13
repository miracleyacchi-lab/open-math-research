import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedHead
import ResearchVerification.Friedland.SquareH2.SatelliteSquareLayout
import ResearchVerification.Friedland.SquareH2.TripleOvermarkNormalization

/-! The singleton layout always exists in the stronger head range.
No imports of the complete finite jet or cross libraries. -/
namespace ResearchVerification.Friedland.SquareH2.RestrictedLayout

open SatelliteSquareLayout
open scoped Nat BigOperators

theorem exists_singleton (m d : ℕ) (hd : 2*(m+d)+3 ≤ 3*m) :
    ∃ L : Layout,L.anchor.val<3 ∧ width L=m ∧ marks L=m+d := by
  let v := m-2*d
  have hv : 3 ≤ v := by dsimp [v]; omega
  have hsum : v+2*d=m := by dsimp [v]; omega
  let a : Fin 4 := ⟨(v-3)%3,by omega⟩
  let k := (v-3)/3
  let l := d/3
  let j : Fin 3 := ⟨d%3,by omega⟩
  have ha : a.val < 3 := by dsimp [a]; omega
  let L : Layout := ⟨a,k,l,j,fun H => (by omega : False).elim⟩
  have hV : 3+a.val+3*k=v := by dsimp [a,k]; omega
  have hU : 3*l+j.val=d := by dsimp [l,j]; omega
  refine ⟨L,ha,?_,?_⟩
  · change 3+a.val+3*k+2*(3*l+j.val)=m
    omega
  · change (if a.val=3 then 8 else 3+a.val)+3*k+3*(3*l+j.val)=m+d
    rw [if_neg (by omega : a.val≠3)]
    omega

def RestrictedRaw : Prop :=
  ∀ m d E : ℕ,5 ≤ m → 2*(m+d)+3 ≤ 3*m →
    ∃ u : TripleOvermarkNormalization.RawParam m d E → ℂ,
      min (3*m*m) ((m+d)*(2*m+1)+3*E) ≤
        (TripleOvermarkNormalization.rawMatrix u).rank

theorem normalized_of_raw (h : RestrictedRaw) :
    RestrictedHead.RestrictedOvermark := by
  intro m d E hm hd
  exact TripleOvermarkNormalization.good_normalized_rank _ (h m d E hm hd)

#print axioms exists_singleton
#print axioms normalized_of_raw
end ResearchVerification.Friedland.SquareH2.RestrictedLayout
