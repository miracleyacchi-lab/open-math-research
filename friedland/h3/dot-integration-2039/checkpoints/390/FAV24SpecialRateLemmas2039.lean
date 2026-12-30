import FAV24PacketLeading2039

namespace RectangularH3.FA2039S
noncomputable section

/-- True signed nonzero leading quotient for two ordered special
velocity classes, using the original normalized monomial differences. -/
def specialPairSign2039 (αl αu βl βu : ℕ) : ℂ :=
  (if αl<αu then 1 else -1)/(if βl<βu then 1 else -1)

theorem specialPairSignNZ2039 (αl αu βl βu : ℕ) : specialPairSign2039 αl αu βl βu≠0 := by
  unfold specialPairSign2039
  split <;> split <;> simp

theorem orderedSpecialNorm2039 {αl αu βl βu : ℕ} (ha:αl≠αu) (hb:βl≠βu)
    (le:min αl αu≤min βl βu) (x y : ℂ) :
    (0:ℂ)^((min βl βu-min αl αu)+min αl αu-(0+min βl βu))*
      (normDiff αl αu x y 0/normDiff βl βu 1 1 0)=
      specialPairSign2039 αl αu βl βu*(if αl<αu then x else y) := by
  have exponent : (min βl βu-min αl αu)+min αl αu-(0+min βl βu)=0 := by omega
  rw [exponent,pow_zero,one_mul]
  -- The denominator is the signed leading coefficient ±1, not a
  -- chosen projection; distinct β is used in these two exact cases.
  unfold specialPairSign2039
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with h'|h'
  · simp [h,h',normDiff_zero_lt h,normDiff_zero_lt h']
  · simp [h,show ¬βl<βu by omega,normDiff_zero_lt h,normDiff_zero_gt h']
  · simp [show ¬αl<αu by omega,h',normDiff_zero_gt h,normDiff_zero_lt h']
  · simp [show ¬αl<αu by omega,show ¬βl<βu by omega,normDiff_zero_gt h,normDiff_zero_gt h']

variable {a r : ℕ} {Q H S : Type*} [DecidableEq H]

/-- Own special deleted pair: the lower velocity exponent determines the
single true exterior recipient. Its other endpoint contributes nothing
in the normalized limit, even when the two class colors differ. -/
theorem orderedSpecialOwnLead2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r) (group : Fin r→H)
    (α β : Fin r→ℕ) (v : Fin r→Fin a→ℂ) (pair : S→Q) (p : S)
    (cl cu : Fin a) (hne:l (pair p)≠u (pair p))
    (hg:group (l (pair p))=group (u (pair p)))
    (ha:α (l (pair p))≠α (u (pair p))) (hb:β (l (pair p))≠β (u (pair p)))
    (hle:min (α (l (pair p))) (α (u (pair p)))≤min (β (l (pair p))) (β (u (pair p))))
    (awayL:cl≠owner (l (pair p)) ∧ cl≠next (owner (l (pair p))))
    (awayU:cu≠owner (l (pair p)) ∧ cu≠next (owner (l (pair p))))
    (vl:∀i,v (l (pair p)) i=if i=cl then 1 else 0)
    (vu:∀i,v (u (pair p)) i=if i=cu then 1 else 0) (i : Fin a) :
    packetLeadRow2039 owner next l u group α β (fun _=>0)
      (fun q=>min (β (l (pair q))) (β (u (pair q)))-min (α (l (pair q))) (α (u (pair q))))
      v i (pair p) p =
        if i=(if α (l (pair p))<α (u (pair p)) then cl else cu) then
          specialPairSign2039 (α (l (pair p))) (α (u (pair p))) (β (l (pair p))) (β (u (pair p)))
        else 0 := by
  unfold packetLeadRow2039
  by_cases bad:i=owner (l (pair p)) ∨ i=next (owner (l (pair p)))
  · rw [if_pos (Or.inr bad)]
    have hnL : i≠cl := fun eq=>bad.elim (fun h=>awayL.1 (eq.symm.trans h)) (fun h=>awayL.2 (eq.symm.trans h))
    have hnU : i≠cu := fun eq=>bad.elim (fun h=>awayU.1 (eq.symm.trans h)) (fun h=>awayU.2 (eq.symm.trans h))
    split <;> simp_all
  · rw [if_neg (fun h=>h.elim hne bad),if_pos hg]
    rw [orderedSpecialNorm2039 ha hb hle,vl i,vu i]
    by_cases hm:α (l (pair p))<α (u (pair p))
    · by_cases hi:i=cl <;> simp [hm,hi]
    · by_cases hi:i=cu <;> simp [hm,hi]

/-- Every true retained special pair within one class has identically
zero numerator, hence zero normalized coefficient for any A,B. -/
theorem equalVelocityLeadZero2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r) (group : Fin r→H)
    (α β : Fin r→ℕ) (A B : S→ℕ) (v : Fin r→Fin a→ℂ) (q : Q) (p : S)
    (ha:α (l q)=α (u q)) (hv:v (l q)=v (u q)) (i : Fin a) :
    packetLeadRow2039 owner next l u group α β A B v i q p=0 := by
  unfold packetLeadRow2039
  split
  · rfl
  · split
    · simp [normDiff,ha,congrFun hv i]
    · rfl

/-- Strict monomial exponent slack, in particular normal α shifted
above every special β, forces zero leading coefficient. -/
theorem strictSlackLeadZero2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r) (group : Fin r→H)
    (α β : Fin r→ℕ) (A B : S→ℕ) (v : Fin r→Fin a→ℂ) (q : Q) (p : S)
    (h:A p+min (β (l q)) (β (u q))<B p+min (α (l q)) (α (u q))) (i : Fin a) :
    packetLeadRow2039 owner next l u group α β A B v i q p=0 := by
  unfold packetLeadRow2039
  split
  · rfl
  · split
    · rw [zero_pow (Nat.sub_ne_zero_of_lt h),zero_mul]
    · rfl

#print axioms specialPairSignNZ2039
#print axioms orderedSpecialNorm2039
#print axioms orderedSpecialOwnLead2039
#print axioms equalVelocityLeadZero2039
#print axioms strictSlackLeadZero2039
end
end RectangularH3.FA2039S
