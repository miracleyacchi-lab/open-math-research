import FAV24PacketOrders2039

namespace RectangularH3.FA2039S
noncomputable section

/-- One mixed packet, zero-based local positions. The two paper rates
are retained literally in the chosen monomial chart. -/
def localAlpha2039 (N q k j : ℕ) : ℕ :=
  if j<k then mainVel2039 N q (j+1) else tailVel2039 N (j-k+1)
def localBeta2039 (N P q k j : ℕ) : ℕ :=
  if j<k then mainSlope2039 N P q k (j+1) else tailSlope2039 N P q (j-k+1)

/-- For an arbitrary-length mixed packet's actual main evaluation, every
possible nonzero cofactor source coordinate other than the eval diagonal
is either the chosen singleton or strictly later. Literal sign and
exponent order are proved uniformly, not by a list of packet lengths. -/
theorem uniform_main_local_lead2039 {k q d : ℕ} (fit : d+1≤k)
    (N P : ℕ) (hN : k<N) (hP : q<P)
    (u : Fin k) (w : Fin d) (v : ℕ→ℂ)
    (j : Fin (k+q)) (hn : j.val≠u.val)
    (support : j=mainPick2039 fit u w ∨ ∀w':Fin d,j≠mainPick2039 fit u w') :
    let s := (mainPick2039 (q:=q) fit u w).val
    let A := min (localAlpha2039 N q k s) (localAlpha2039 N q k u.val)
    let B := min (localBeta2039 N P q k s) (localBeta2039 N P q k u.val)
    A+min (localBeta2039 N P q k j.val) (localBeta2039 N P q k u.val)≤
      B+min (localAlpha2039 N q k j.val) (localAlpha2039 N q k u.val) ∧
    normLead2039 (localAlpha2039 N q k j.val) (localAlpha2039 N q k u.val)
      (localBeta2039 N P q k j.val) (localBeta2039 N P q k u.val) A B
      (v j.val) (v u.val) =
        (if j=mainPick2039 fit u w then -v (min j.val u.val) else 0) := by
  dsimp only
  let s := (mainPick2039 (q:=q) fit u w).val
  have hs:k>s := mainPick_main2039 fit u w
  have hu:u.val<k := u.isLt
  have hsn:s≠u.val := by
    intro h
    apply mainPick_not_eval2039 (q:=q) fit u w
    exact Fin.ext h
  rcases support with rfl|unpicked
  · have hsEq : (mainPick2039 (q:=q) fit u w).val=s := rfl
    simp only [if_pos rfl]
    rw [hsEq]
    constructor
    · omega
    · by_cases h:s<u.val
      · obtain ⟨ha,hb⟩ := mainOrder2039 N P q k (s+1) (u.val+1) (by omega) (by omega)
        have hmin : min s u.val=s := min_eq_left h.le
        simp only [localAlpha2039,localBeta2039,if_pos hs,if_pos hu,hmin]
        apply normLead_opposite2039 _ _ _ _ _ _ _ _ ha hb
        rw [min_eq_left ha.le,min_eq_right hb.le]
        omega
      · have h':u.val<s := by omega
        obtain ⟨ha,hb⟩ := mainOrder2039 N P q k (u.val+1) (s+1) (by omega) (by omega)
        have hmin : min s u.val=u.val := min_eq_right h'.le
        simp only [localAlpha2039,localBeta2039,if_pos hs,if_pos hu,hmin]
        apply normLead_opposite_rev2039 _ _ _ _ _ _ _ _ ha hb
        rw [min_eq_right ha.le,min_eq_left hb.le]
        omega
  · have hsupp : j≠mainPick2039 fit u w := unpicked w
    simp only [if_neg hsupp]
    have strict :
        min (localAlpha2039 N q k s) (localAlpha2039 N q k u.val)+
        min (localBeta2039 N P q k j.val) (localBeta2039 N P q k u.val) <
        min (localBeta2039 N P q k s) (localBeta2039 N P q k u.val)+
        min (localAlpha2039 N q k j.val) (localAlpha2039 N q k u.val) := by
      by_cases hj:j.val<k
      · let j0 : Fin k := ⟨j.val,hj⟩
        have later : s<j.val := mainPick_dominates2039 (q:=q) fit u w j0
          (fun e=>hn (congrArg Fin.val e))
          (fun w' eq=>unpicked w' (Fin.ext (congrArg Fin.val eq).symm))
        simpa [localAlpha2039,localBeta2039,hs,hu,hj] using
          laterMainVanishing2039 N P q k (s+1) (j.val+1) (u.val+1)
            (by omega) (by omega) (by omega) (by omega)
      · have hq : j.val-k+1≤q := by omega
        simpa [localAlpha2039,localBeta2039,hs,hu,hj] using
          tailVanishingAtMain2039 N P q k (s+1) (u.val+1) (j.val-k+1)
            hN hP (by omega) (by omega) (by omega) hq
    exact ⟨strict.le,normLead_strict2039 _ _ _ _ _ _ _ _ strict⟩

#print axioms uniform_main_local_lead2039
end
end RectangularH3.FA2039S
