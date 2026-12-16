import ThirdStrip50
import FluxGrid39

/-! Direct residual reduction with five digits discharged already.
The other three digits have their exact transfer bounds, not a
freestanding dimension assertion. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Shift
variable {b c m K D l e r u g : ℕ}

theorem cold_or_transfer (P : Strip b c m K D l e r u) :
    GridSpan 6 b c (expected 6 b c) ∨
    (r≤2 ∧ expected 6 b c=3*m+1 ∧ c≤2*m ∧ u≤2*D+4) ∨
    (r=5 ∧ expected 6 b c=3*m+2 ∧ l<m ∧ K+l+1<u ∧ u≤K+l+D+2 ∧
      m+4<u ∧ u≤m+2*D+6) := by
  have H := branches P
  obtain ⟨hD,he,hr,hr',_,_,hb,hm,hc,hk,hl,_,hh⟩ := P
  rcases H with h|⟨hR,h₁,h₂,h₃⟩|h|h
  · exact .inr (.inl h)
  · have hx : m*(b+c+4)=m*(b+c+2)+2*m := by ring
    exact .inl (Orbit.six_unequal hR (by omega) (by omega) (by omega) h₁
      (by omega) (by omega))
  · exact .inr (.inr h)
  exact .inl (six_balanced (by omega) (by omega) (by omega) h)

theorem five_digits (hg : 4≤g) (h : c+g=3*b) (hw : (g+10)^2≤b)
    (h₁ : (b+c+4)%8≠1) (h₂ : (b+c+4)%8≠2) (h₅ : (b+c+4)%8≠5) :
    GridSpan 6 b c (expected 6 b c) := by
  obtain ⟨m,K,D,l,e,r,u,P⟩ := strip hg h hw
  have h₀ : b+c+4=8*D+16+r := by
    have := P.hb;have := P.hm;have := P.hc;have := P.hk;have := P.hl
    omega
  have hr := P.hr
  rcases cold_or_transfer P with H|H|H
  · exact H
  · have := H.1;omega
  have := H.1;omega

#print axioms cold_or_transfer
#print axioms five_digits
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Shift
