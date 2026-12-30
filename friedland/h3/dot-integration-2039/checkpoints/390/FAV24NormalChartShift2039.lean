import FAV24PacketLeading2039

namespace RectangularH3.FA2039S
noncomputable section

/-- Common shift of both actual numerator exponents preserves the
normalized two-term difference identically. -/
theorem normDiff_shift2039 (H a b : ℕ) (x y t : ℂ) :
    normDiff (H+a) (H+b) x y t=normDiff a b x y t := by
  have hm:min (H+a) (H+b)=H+min a b := by omega
  unfold normDiff
  rw [hm,show H+a-(H+min a b)=a-min a b by omega,
    show H+b-(H+min a b)=b-min a b by omega]

/-- The original normal order inequality after the same α/A shift. -/
theorem normalOrderShift2039 (H αl αu βl βu A B : ℕ)
    (h : A+min βl βu≤B+min αl αu) :
    H+A+min βl βu≤B+min (H+αl) (H+αu) := by
  have hm:min (H+αl) (H+αu)=H+min αl αu := by omega
  rw [hm]
  omega

variable {a r : ℕ} {Q P H H' : Type*} [DecidableEq H] [DecidableEq H']

/-- Refine dummy group labels and change the actual special velocities
without affecting a supported true normal cofactor pair. Its endpoints
retain the same normal group relation, β and v, and both α and A get the
same shift. This is equality of actual normalized coefficient entries,
not a diagonal rank comparison. -/
theorem normalLeadShift2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (group : Fin r→H) (group' : Fin r→H')
    (α β α' β' : Fin r→ℕ) (A B A' B' : P→ℕ)
    (v v' : Fin r→Fin a→ℂ) (shift : ℕ) (i : Fin a) (q : Q) (p : P)
    (hgroup : group' (l q)=group' (u q) ↔ group (l q)=group (u q))
    (hal : α' (l q)=shift+α (l q)) (hau : α' (u q)=shift+α (u q))
    (hbl : β' (l q)=β (l q)) (hbu : β' (u q)=β (u q))
    (hA : A' p=shift+A p) (hB:B' p=B p)
    (hvl : v' (l q) i=v (l q) i) (hvu : v' (u q) i=v (u q) i) :
    packetLeadRow2039 owner next l u group' α' β' A' B' v' i q p=
      packetLeadRow2039 owner next l u group α β A B v i q p := by
  unfold packetLeadRow2039
  by_cases bad:l q=u q ∨ i=owner (l q) ∨ i=next (owner (l q))
  · simp only [if_pos bad]
  · simp only [if_neg bad]
    by_cases hg:group (l q)=group (u q)
    · rw [if_pos (hgroup.mpr hg),if_pos hg,hal,hau,hbl,hbu,hA,hB,hvl,hvu,normDiff_shift2039]
      have hm:min (shift+α (l q)) (shift+α (u q))=shift+min (α (l q)) (α (u q)) := by omega
      rw [hm]
      have he:B p+(shift+min (α (l q)) (α (u q)))-(shift+A p+min (β (l q)) (β (u q)))=
          B p+min (α (l q)) (α (u q))-(A p+min (β (l q)) (β (u q))) := by omega
      rw [he]
    · rw [if_neg (fun h=>hg (hgroup.mp h)),if_neg hg]

#print axioms normDiff_shift2039
#print axioms normalOrderShift2039
#print axioms normalLeadShift2039
end
end RectangularH3.FA2039S
