import FAV24PacketIndices2039
import FAV24LeadingModes2039

namespace RectangularH3.FA2039S

/-- An unselected main coordinate, different from the real evaluation
label, is later than EVERY selected main coordinate. -/
theorem mainPick_dominates2039 {k q d : ℕ} (fit : d+1≤k)
    (u : Fin k) (w : Fin d) (j : Fin k) (different : j≠u)
    (notSelected : ∀v:Fin d,mainPick2039 (q:=q) fit u v ≠
      Fin.castLEEmb (show k≤k+q by omega) j) :
    (mainPick2039 (q:=q) fit u w).val<j.val := by
  by_contra h
  have hj : j.val≤(mainPick2039 (q:=q) fit u w).val := by omega
  have hneq : j.val≠u.val := fun h=>different (Fin.ext h)
  have hp : (mainPick2039 (q:=q) fit u w).val=
      if w.val<u.val then w.val else w.val+1 := rfl
  rw [hp] at hj
  by_cases hu : j.val<u.val
  · have jsmall : j.val<d := by
      split at hj <;> omega
    let v : Fin d := ⟨j.val,jsmall⟩
    apply notSelected v
    apply Fin.ext
    change (if j.val<u.val then j.val else j.val+1)=j.val
    rw [if_pos hu]
  · have hu' : u.val<j.val := by omega
    have jsmall : j.val-1<d := by split at hj <;> omega
    let v : Fin d := ⟨j.val-1,jsmall⟩
    apply notSelected v
    apply Fin.ext
    change (if j.val-1<u.val then j.val-1 else (j.val-1)+1)=j.val
    rw [if_neg (by omega)]
    omega

/-- Every earlier terminal source is among the chosen d coordinates. -/
theorem earlierTail_selected2039 {k q d : ℕ} (fit : d+1≤k) (tailFit : q≤d)
    (h j : Fin q) (jh : j.val<h.val) :
    ∃w:Fin d,tailPick2039 fit tailFit h w=(⟨k+j.val,by omega⟩:Fin (k+q)) := by
  let w : Fin d := ⟨j.val,by omega⟩
  refine ⟨w,Fin.ext ?_⟩
  exact tailPick_earlier2039 fit tailFit h w jh

/-- Any later terminal coefficient is strictly after the earlier-tail
leader, even though the terminal main block shares the h-th exponent. -/
theorem laterTailAfterEarlier2039 (N P q j h v : ℕ)
    (hN : 0<N) (hP : 0<P) (jh : j<h) (hv : h<v) (vq : v≤q) :
    tailVel2039 N j + min (tailSlope2039 N P q v) (tailSlope2039 N P q h) <
      tailSlope2039 N P q h + min (tailVel2039 N v) (tailVel2039 N h) := by
  have av := Nat.mul_lt_mul_of_pos_left jh hN
  have bv := laterTerminalVanishing2039 N P q h v hN hP hv vq
  change tailVel2039 N j<tailVel2039 N h at av
  omega

/-- A prior terminal singleton has earlier exponent than all main
source terms at that terminal evaluation. -/
theorem mainAfterEarlierTail2039 (N P q k j h v : ℕ)
    (hN : 0<N) (hP : 0<P) (jh : j<h) (hh : 1≤h) (hq : h≤q) :
    tailVel2039 N j+min (mainSlope2039 N P q k v) (tailSlope2039 N P q h) <
      tailSlope2039 N P q h+min (mainVel2039 N q v) (tailVel2039 N h) := by
  obtain ⟨av,bv⟩ := mixedPairMin2039 N P q k v h hN hP hh hq
  rw [av,bv]
  unfold tailVel2039
  have := Nat.mul_lt_mul_of_pos_left jh hN
  omega

#print axioms mainPick_dominates2039
#print axioms earlierTail_selected2039
#print axioms laterTailAfterEarlier2039
#print axioms mainAfterEarlierTail2039
end RectangularH3.FA2039S
