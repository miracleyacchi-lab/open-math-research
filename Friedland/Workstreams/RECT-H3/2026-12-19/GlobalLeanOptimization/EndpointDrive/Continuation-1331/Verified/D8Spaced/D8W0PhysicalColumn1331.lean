import D8FixedTraceEndpoint1248

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix D8WidePair1139
open scoped Matrix BigOperators
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev cap := case3aD8Cap1104
abbrev W0Vars1331 := windowVars (c:=375) (f:=8) cap archiveDim1248 0
private abbrev mark375 : Fin case3aD8Input1104.r := ⟨375,by decide⟩

noncomputable def w0Column1331 (s : introduced (c:=375) cap 0) (j : Fin 8) :
    W0Vars1331 → F :=
  fun v => if v = Sum.inr (s,j) then 1 else 0

theorem w0_test_eq_weighted_column1331 (s : introduced (c:=375) cap 0) (j : Fin 8) (r : Fin 49) :
    case3aD8Test1104 pairBasis 0
      (bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
        (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
        (w0Column1331 s j)) r =
      ∑ i : Fin 57, (case3aD8WindowWeight1104 0 s.val *
        case3aD8C1104 pairBasis mark375 r i) * archiveFresh1248 s.val i j := by
  classical
  let e := w0Column1331 s j
  let v := bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
    (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0) e
  have hcap : cap 0 = 0 := by decide
  have hvec (t : Fin 375) (i : Fin 57) :
      v t i = if t = s.val then archiveFresh1248 s.val i j else 0 := by
    unfold v bandPreRead1104
    rw [dif_neg (by rw [hcap]; omega)]
    split
    · rename_i ht
      rw [Matrix.mulVec,dotProduct]
      dsimp [e,w0Column1331]
      by_cases h : t = s.val
      · subst t
        simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
        simp
      · have hh (k : Fin 8) : Sum.inr (⟨t,Nat.le_of_not_gt (by rw [hcap]; omega),ht⟩,k)
            ≠ (Sum.inr (s,j) : W0Vars1331) := by
          intro q
          exact h (congrArg (fun z : introduced (c:=375) cap 0 × Fin 8 => z.1.val)
            (Sum.inr.inj q))
        simp [hh,h]
    · rename_i hn
      have h : t ≠ s.val := fun he => hn (he ▸ s.property.2)
      simp [h]
  change case3aD8Test1104 pairBasis 0 v r = _
  rw [case3aD8Test1104, dif_pos (by decide)]
  change (case3aD8C1104 pairBasis mark375).mulVec _ r = _
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (∑ t : Fin 375, case3aD8WindowWeight1104 0 t * v t i) =
      case3aD8WindowWeight1104 0 s.val * archiveFresh1248 s.val i j := by
    simp [hvec]
  calc
    _ = case3aD8C1104 pairBasis mark375 r i * (case3aD8WindowWeight1104 0 s.val * archiveFresh1248 s.val i j) :=
      congrArg (fun x => case3aD8C1104 pairBasis mark375 r i * x) hs
    _ = _ := (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

#print axioms w0_test_eq_weighted_column1331
end RectangularH3.LowDeficit.BAND.D8Terminal
