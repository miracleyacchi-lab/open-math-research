import FAV24UniformLocalMain2039

namespace RectangularH3.FA2039S
noncomputable section

/-- Earlier-tail singleton in an arbitrary actual mixed packet. All
complement coordinates either are main terms or later terminal terms.
The selected predecessor alone survives, with its literal negative sign. -/
theorem uniform_earlier_tail_local_lead2039 {k q d : ℕ} (fit : d+1≤k) (qfit : q≤d)
    (N P : ℕ) (hN : 0<N) (hP : 0<P)
    (h : Fin q) (w : Fin d) (earlier : w.val<h.val) (v : ℕ→ℂ)
    (j : Fin (k+q)) (hn : j.val≠k+h.val)
    (support : j=tailPick2039 fit qfit h w ∨ ∀w':Fin d,j≠tailPick2039 fit qfit h w') :
    let s := (tailPick2039 fit qfit h w).val
    let u := k+h.val
    let A := min (localAlpha2039 N q k s) (localAlpha2039 N q k u)
    let B := min (localBeta2039 N P q k s) (localBeta2039 N P q k u)
    A+min (localBeta2039 N P q k j.val) (localBeta2039 N P q k u)≤
      B+min (localAlpha2039 N q k j.val) (localAlpha2039 N q k u) ∧
    normLead2039 (localAlpha2039 N q k j.val) (localAlpha2039 N q k u)
      (localBeta2039 N P q k j.val) (localBeta2039 N P q k u) A B
      (v j.val) (v u) =
        (if j=tailPick2039 fit qfit h w then -v j.val else 0) := by
  dsimp only
  let s := (tailPick2039 fit qfit h w).val
  let u := k+h.val
  have hs : s=k+w.val := tailPick_earlier2039 fit qfit h w earlier
  have hu : u=k+h.val := rfl
  have αs : localAlpha2039 N q k s=tailVel2039 N (w.val+1) := by
    simp [localAlpha2039,hs]
  have αu : localAlpha2039 N q k u=tailVel2039 N (h.val+1) := by
    simp [localAlpha2039,hu]
  have βs : localBeta2039 N P q k s=tailSlope2039 N P q (w.val+1) := by
    simp [localBeta2039,hs]
  have βu : localBeta2039 N P q k u=tailSlope2039 N P q (h.val+1) := by
    simp [localBeta2039,hu]
  obtain ⟨ha,hb⟩ := tailOrder2039 N P q (w.val+1) (h.val+1) hN hP
    (by omega) (by omega)
  rcases support with rfl|unpicked
  · change _ ∧ normLead2039 _ _ _ _ _ _ _ _=_
    simp only [if_pos rfl]
    rw [show (tailPick2039 fit qfit h w).val=s from rfl,αs,αu,βs,βu]
    constructor
    · omega
    · apply normLead_opposite2039 _ _ _ _ _ _ _ _ ha hb
      rw [min_eq_left ha.le,min_eq_right hb.le]
      omega
  · simp only [if_neg (unpicked w)]
    have strict :
        min (localAlpha2039 N q k s) (localAlpha2039 N q k u)+
        min (localBeta2039 N P q k j.val) (localBeta2039 N P q k u) <
        min (localBeta2039 N P q k s) (localBeta2039 N P q k u)+
        min (localAlpha2039 N q k j.val) (localAlpha2039 N q k u) := by
      rw [αs,αu,βs,βu,min_eq_left ha.le,min_eq_right hb.le]
      by_cases hj:j.val<k
      · simpa [localAlpha2039,localBeta2039,hj] using mainAfterEarlierTail2039
          N P q k (w.val+1) (h.val+1) (j.val+1) hN hP (by omega) (by omega) (by omega)
      · have jlate : k+h.val<j.val := by
          by_contra hh
          have je : j.val-k<h.val := by omega
          let z : Fin q := ⟨j.val-k,by omega⟩
          obtain ⟨p,hp⟩ := earlierTail_selected2039 fit qfit h z je
          exact unpicked p (Fin.ext (by rw [hp]; change j.val=k+(j.val-k);omega))
        simpa [localAlpha2039,localBeta2039,hj] using laterTailAfterEarlier2039
          N P q (w.val+1) (h.val+1) (j.val-k+1) hN hP
            (by omega) (by omega) (by omega)
    exact ⟨strict.le,normLead_strict2039 _ _ _ _ _ _ _ _ strict⟩

/-- All main-source terms at a terminal-combination evaluation have
the identical positive terminal direction; a surviving complement
terminal is strictly later. This is the original arbitrary-length
weight packing's genuine linear-combination arm. -/
theorem uniform_terminal_main_local_lead2039 {k q d : ℕ} (fit : d+1≤k) (qfit : q≤d)
    (N P : ℕ) (hN : 0<N) (hP : 0<P)
    (h : Fin q) (w : Fin d) (later : h.val≤w.val) (v : ℕ→ℂ)
    (j : Fin (k+q)) (hn : j.val≠k+h.val)
    (support : j.val<k ∨ ∀w':Fin d,j≠tailPick2039 fit qfit h w') :
    let s := (tailPick2039 fit qfit h w).val
    let u := k+h.val
    let A := min (localAlpha2039 N q k s) (localAlpha2039 N q k u)
    let B := min (localBeta2039 N P q k s) (localBeta2039 N P q k u)
    A+min (localBeta2039 N P q k j.val) (localBeta2039 N P q k u)≤
      B+min (localAlpha2039 N q k j.val) (localAlpha2039 N q k u) ∧
    normLead2039 (localAlpha2039 N q k j.val) (localAlpha2039 N q k u)
      (localBeta2039 N P q k j.val) (localBeta2039 N P q k u) A B
      (v j.val) (v u) = (if j.val<k then v u else 0) := by
  dsimp only
  let s := (tailPick2039 fit qfit h w).val
  let u := k+h.val
  have hs : s=w.val-h.val := tailPick_main2039 fit qfit h w later
  have hs' : s<k := by omega
  have hu : u=k+h.val := rfl
  have αu : localAlpha2039 N q k u=tailVel2039 N (h.val+1) := by
    simp [localAlpha2039,hu]
  have βu : localBeta2039 N P q k u=tailSlope2039 N P q (h.val+1) := by
    simp [localBeta2039,hu]
  obtain ⟨sa,sb⟩ := mixedPairMin2039 N P q k (s+1) (h.val+1) hN hP
    (by omega) (by omega)
  have hA : min (localAlpha2039 N q k s) (localAlpha2039 N q k u)=tailVel2039 N (h.val+1) := by
    rw [localAlpha2039,if_pos hs',αu,sa]
  have hB : min (localBeta2039 N P q k s) (localBeta2039 N P q k u)=tailSlope2039 N P q (h.val+1) := by
    rw [localBeta2039,if_pos hs',βu,sb]
  change _ ∧ normLead2039 _ _ _ _ _ _ _ _=_
  rw [show (tailPick2039 fit qfit h w).val=s from rfl]
  rw [hA,hB,αu,βu]
  rcases support with hj|unpicked
  · rw [localAlpha2039,if_pos hj,localBeta2039,if_pos hj,if_pos hj]
    obtain ⟨ja,jb⟩ := mixedPairMin2039 N P q k (j.val+1) (h.val+1) hN hP
      (by omega) (by omega)
    obtain ⟨ha,hb⟩ := mixedOrder2039 N P q k (j.val+1) (h.val+1) hN hP
      (by omega) (by omega)
    constructor
    · rw [ja,jb];omega
    · exact normLead_same_rev2039 _ _ _ _ _ _ _ _ ha hb (by omega)
  · by_cases hj:j.val<k
    · rw [localAlpha2039,if_pos hj,localBeta2039,if_pos hj,if_pos hj]
      obtain ⟨ja,jb⟩ := mixedPairMin2039 N P q k (j.val+1) (h.val+1) hN hP
        (by omega) (by omega)
      obtain ⟨ha,hb⟩ := mixedOrder2039 N P q k (j.val+1) (h.val+1) hN hP
        (by omega) (by omega)
      constructor
      · rw [ja,jb];omega
      · exact normLead_same_rev2039 _ _ _ _ _ _ _ _ ha hb (by omega)
    · rw [localAlpha2039,if_neg hj,localBeta2039,if_neg hj,if_neg hj]
      have jlate : k+h.val<j.val := by
        by_contra hh
        have je : j.val-k<h.val := by omega
        let z : Fin q := ⟨j.val-k,by omega⟩
        obtain ⟨p,hp⟩ := earlierTail_selected2039 fit qfit h z je
        exact unpicked p (Fin.ext (by rw [hp]; change j.val=k+(j.val-k);omega))
      have strict := laterTerminalVanishing2039 N P q (h.val+1) (j.val-k+1) hN hP
        (by omega) (by omega)
      exact ⟨strict.le,normLead_strict2039 _ _ _ _ _ _ _ _ strict⟩

#print axioms uniform_earlier_tail_local_lead2039
#print axioms uniform_terminal_main_local_lead2039
end
end RectangularH3.FA2039S
