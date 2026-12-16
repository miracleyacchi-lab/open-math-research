import FourOwnerCounts

namespace RectangularH3.FourOwner

/-- Arithmetic record for one site of the nonnegative-D four-owner cycle.
It describes the actual own, incoming and exterior slots that need to
be realized by the subsequent geometry. -/
structure FourSlots (a b c r m D y h s t u v : ℤ) : Prop where
  deficit_formula :
    (b-m-v)*(c-(m+u)-(m+v))-(r-(m+u)-(m+v)) = receiverDemand a m D y h u v
  donor_capacity :
    max 0 ((b-m-v)*(c-(m+u)-(m+v))-(r-(m+u)-(m+v))) ≤ (m+s)*(D+s+t)
  room : D+s+t+1≤b-m-v
  source_room : D+s+t-1≤m+s-(b-m-v)
  third_free : 0<c-(m+u)-(m+v)
  square_room :
    m+s=b-m-v → 0<D+s+t →
      max 0 ((b-m-v)*(c-(m+u)-(m+v))-(r-(m+u)-(m+v))) ≤ (m+s)-1

theorem four_slots {a b c r m D y h s t u v : ℤ}
    (ha : 4≤a) (hm : 1≤m) (hD : 0≤D) (hy : 0≤y) (hpos : 0<2*D+y)
    (hh : 0≤h) (hY : a*y≤4*h)
    (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (hfour : y≤s+t+u+v) (hb : 3*D+8≤b)
    (hmD : 2*m=b+D) (hcr : c=a+b-2+2*D+y) (hR : r=a*m+h) :
    FourSlots a b c r m D y h s t u v := by
  have hnum : (b-m-v)*(c-(m+u)-(m+v))-(r-(m+u)-(m+v)) =
      receiverDemand a m D y h u v := by
    rw [hcr,hR,show b=2*m-D by omega]
    unfold receiverDemand
    ring
  obtain ⟨hl,hr⟩ := slot_room hb hmD hs.2 ht.2 hv
  refine ⟨hnum,?_,hl,hr,by omega,?_⟩
  · rw [hnum]
    exact (receiver_bound ha hm hD hy hh hY hs ht hu hv hfour).trans
      (mul_le_mul_of_nonneg_right (show m≤m+s by omega) (show 0≤D+s+t by omega))
  · intro hsq hder
    have hd : D=0 := by omega
    have hs0 : s=0 := by omega
    have hv0 : v=0 := by omega
    have ht1 : t=1 := by omega
    rw [hnum,hd,hs0,hv0,add_zero]
    exact square_leave_one ha hm hu hy hh hY (by omega)

#print axioms four_slots
end RectangularH3.FourOwner
