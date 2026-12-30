import FA1335ActualReceiver2039
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S RectangularH3
noncomputable section

/-- Target: first literal variable-length V24 packet plan.
All 258 actual transfer columns and all 13 actual receivers must be
consumed. On strict/K acceptance this is an unconditional GridSpan
for 13×13×35, r=101 only, NOT a whole FA proof or verified root guard. -/
theorem grid_actual_1335_2039 : GridSpan 13 13 35 101 := by
  classical
  have inj : Function.Injective center := by
    intro x y h
    apply Fin.ext
    change (x.val:ℂ)=(y.val:ℂ) at h
    exact_mod_cast h
  apply grid_of_actual_receiver_witnesses2039 owner next
    (nextOwner_noFix2039 (a:=a) (by decide)) l u (fun q=>q.2)
    source evalMark basis src q0 qs dest l_q0 l_qs u_q0 u_qs complementNext
    G (by decide) group center inj alpha beta Aexp Bexp v
    (fun q h hg=>slopesDistinct (l q) (u q) h hg)
  · intro q p h hn hg
    have he := actualEval p q h
    rw [he] at hn hg ⊢
    exact (actualOrders p q h).1 hn hg
  · intro q p h hg
    have he := actualEval p q h
    rw [he] at hg ⊢
    exact (actualOrders p q h).2 hg
  · exact fun i q p hi h=>actualIsolated p q h i hi
  · exact actualReceiverFull

#print axioms grid_actual_1335_2039
end
end RectangularH3.FAActual13352039
