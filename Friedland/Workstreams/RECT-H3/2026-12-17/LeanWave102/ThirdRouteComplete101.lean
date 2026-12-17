import ThirdCanonicalCriticalBand101
import ThirdNegativeCriticalWidth101
import ThirdFourOwnerWidth101

namespace RectangularH3.EarlyTransport46

/-- Classification into the precise five routes of the third-gap paper.
The final branch describes only the bounded region before its internal gates. -/
inductive ThirdRoute101 (a b : Nat) : Prop
  | small : a≤8 → ThirdRoute101 a b
  | four : 17≤b → thirdCritical101 a b=thirdFourRank101 a b → ThirdRoute101 a b
  | canonical (s : Nat) : s<a →
      s*(a+b-2-s+1)≤a*b-thirdCritical101 a b →
      a*b-thirdCritical101 a b<(s+1)*(a+b-2-s) →
      a*b-thirdCritical101 a b≤s*(a+b-2) → ThirdRoute101 a b
  | analytic : 25≤a → 6*a≤b → 696≤b →
      thirdCritical101 a b≠thirdFourRank101 a b → ThirdRoute101 a b
  | finite : ((9≤a ∧ a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨
      (25≤a ∧ a<116 ∧ b<696)) → ThirdRoute101 a b

/-- Every ordered (a,b) in the official third-gap domain is in a prescribed
route, with no hidden unbounded loss from a failed analytic size hypothesis. -/
theorem third_route_complete101 {a b : Nat} (ha : 4≤a) (hab : a≤b) :
    ThirdRoute101 a b := by
  by_cases hsmall : a≤8
  · exact .small hsmall
  by_cases hfour : 17≤b ∧ thirdCritical101 a b=thirdFourRank101 a b
  · exact .four hfour.1 hfour.2
  obtain ⟨s,hs,hlo,hhi⟩ := third_canonical_critical_band101 ha hab
  by_cases hcos : a*b-thirdCritical101 a b≤s*(a+b-2)
  · exact .canonical s hs hlo hhi hcos
  have hneg : s*(a+b-2)<a*b-thirdCritical101 a b := by omega
  have hwide (ha' : 25≤a) (hba : 6*a≤b) (hb : 696≤b) : ThirdRoute101 a b := by
    exact .analytic ha' hba hb (fun h => hfour ⟨by omega,h⟩)
  by_cases haL : 116≤a
  · have h := third_negative_critical_width101 haL hab hneg hhi
    exact hwide (by omega) h.1 h.2
  by_cases haM : 25≤a
  · by_cases hb : 696≤b
    · exact hwide haM (by omega) hb
    · exact .finite (Or.inr ⟨haM,by omega,by omega⟩)
  · by_cases hb : (3*a-1)*(2*a-1)<2*b
    · have h := third_four_owner_width101 ha hb
      exact .four h.1 h.2
    · exact .finite (Or.inl ⟨by omega,by omega,by omega⟩)

#print axioms third_route_complete101
end RectangularH3.EarlyTransport46
