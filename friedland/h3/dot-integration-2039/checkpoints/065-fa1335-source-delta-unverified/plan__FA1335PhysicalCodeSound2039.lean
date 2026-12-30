import FA1335PhysicalRateChecks2039

open RectangularH3.FA2039S Matrix
namespace RectangularH3.FAActual13352039
noncomputable section

/-- The exact signed integer code is the literal physical complex
coefficient limit, not an approximate check at finitely many t values. -/
theorem leadRow_code (p : Fin ntr) (q : Pair)
    (hq : u q=evalMark p) (ho : orderOK p (l q)) (i : Fin a) :
    packetLeadRow2039 owner next l u group alpha beta Aexp Bexp v i q p =
      (leadCode p (l q) i : ℂ) := by
  classical
  unfold packetLeadRow2039 leadCode
  rw [hq]
  by_cases hm : l q=evalMark p ∨ i=owner (l q) ∨ i=next (owner (l q))
  · have ho : l q=evalMark p ∨ i=owner (l q) ∨ i=next (owner (l q)) ∨
      group (l q)≠group (evalMark p) := by
      rcases hm with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    simp [hm,ho]
  · by_cases hg : group (l q)=group (evalMark p)
    · have hcm : ¬(l q=evalMark p ∨ i=owner (l q) ∨ i=next (owner (l q)) ∨
        group (l q)≠group (evalMark p)) := by
        intro h
        rcases h with h|h|h|h
        · exact hm (.inl h)
        · exact hm (.inr (.inl h))
        · exact hm (.inr (.inr h))
        · exact h hg
      simp only [if_neg hm,if_pos hg,if_neg hcm]
      change normLead2039 (alpha (l q)) (alpha (evalMark p))
        (beta (l q)) (beta (evalMark p)) (Aexp p) (Bexp p) (v (l q) i) (v (evalMark p) i)=_
      have hn : l q≠evalMark p := fun h=>hm (.inl h)
      have hle := ho.1 hn hg
      by_cases he : Aexp p+min (beta (l q)) (beta (evalMark p))=
          Bexp p+min (alpha (l q)) (alpha (evalMark p))
      · rw [normLead_equal2039 _ _ _ _ _ _ _ _ he,if_pos he]
        rcases lt_or_gt_of_ne (velocitiesDistinct _ _ hn hg) with ha|ha <;>
          rcases lt_or_gt_of_ne (slopesDistinct _ _ hn hg) with hb|hb
        · rw [normDiff_zero_lt ha,normDiff_zero_lt hb]
          simp only [div_one,if_pos ha,if_pos hb]
          by_cases h:i=dir (l q) <;> simp [v,h]
        · rw [normDiff_zero_lt ha,normDiff_zero_gt hb]
          simp only [div_neg,div_one,if_pos ha,if_neg (not_lt.mpr hb.le)]
          by_cases h:i=dir (l q) <;> simp [v,h]
        · rw [normDiff_zero_gt ha,normDiff_zero_lt hb]
          simp only [div_one,if_neg (not_lt.mpr ha.le),if_pos hb]
          by_cases h:i=dir (evalMark p) <;> simp [v,h]
        · rw [normDiff_zero_gt ha,normDiff_zero_gt hb]
          simp only [div_neg,neg_neg,div_one,if_neg (not_lt.mpr ha.le),if_neg (not_lt.mpr hb.le)]
          by_cases h:i=dir (evalMark p) <;> simp [v,h]
      · rw [normLead_strict2039 _ _ _ _ _ _ _ _ (lt_of_le_of_ne hle he),if_neg he]
        simp
    · have hcm : l q=evalMark p ∨ i=owner (l q) ∨ i=next (owner (l q)) ∨
        group (l q)≠group (evalMark p) := .inr (.inr (.inr hg))
      simp [hm,hg,hcm]

/-- Only the actual possible cofactor support is tested. Its actual
integer code equals the full selected singleton/main-combination mask. -/
theorem actualOrders (p : Fin ntr) (q : Pair)
    (h : cofactorIndexSupport2039 src q0 qs q p) : orderOK p (l q) := by
  rcases h with h|⟨z,hz,h⟩
  · rw [h,l_q0]
    exact sourceOrder p
  · rw [h,l_qs p z hz]
    exact complementOrder p z hz

theorem actualEval (p : Fin ntr) (q : Pair)
    (h : cofactorIndexSupport2039 src q0 qs q p) : u q=evalMark p := by
  rcases h with h|⟨z,hz,h⟩
  · rw [h,u_q0]
  · rw [h,u_qs p z hz]

theorem actualCode (p : Fin ntr) (q : Pair)
    (h : cofactorIndexSupport2039 src q0 qs q p) (i : Fin a) :
    packetLeadRow2039 owner next l u group alpha beta Aexp Bexp v i q p =
      (expectedCode p (l q) i : ℂ) := by
  rw [leadRow_code p q (actualEval p q h) (actualOrders p q h)]
  rcases h with h|⟨z,hz,h⟩
  · rw [h,l_q0,sourceCode]
  · rw [h,l_qs p z hz,complementCode p z hz]

theorem actualIsolated (p : Fin ntr) (q : Pair)
    (h : cofactorIndexSupport2039 src q0 qs q p) (i : Fin a) (hi : i≠dest p) :
    packetLeadRow2039 owner next l u group alpha beta Aexp Bexp v i q p=0 := by
  rw [actualCode p q h]
  simp [expectedCode,hi]

#print axioms leadRow_code
#print axioms actualOrders
#print axioms actualCode
#print axioms actualIsolated
end
end RectangularH3.FAActual13352039
