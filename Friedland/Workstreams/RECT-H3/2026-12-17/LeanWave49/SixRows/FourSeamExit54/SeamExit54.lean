import SeamBills54
import WideBackFinal30

namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
variable {b c : ℕ} {j : ℤ}

def Kit (b c : ℕ) : Prop :=
  ∃ m K D l k d n j s t, Terms b c m K D l k d n j s t ∧
    expected 6 b c=m+(n+(m+1))

theorem signed_exit (hs : Strict 6 b c) (hw : Width b j)
    (he : (deficit 6 b c : ℤ)=2*b+j) :
    GridSpan 6 b c (expected 6 b c) ∨ Kit b c := by
  obtain ⟨hr,hl⟩ := critical_eq hw he
  have hb := hw.base
  by_cases hz : j=0
  · exact .inl (Wide29.integral_middle hs ⟨4,by omega⟩)
  by_cases hi : j=8 ∧ c+4=2*b
  · exact .inl (Wide29.integral_third hs ⟨2,by omega⟩)
  have hi' : j=8 → c+4≠2*b := fun a b => hi ⟨a,b⟩
  let m := expected 6 b c/3
  have hm : expected 6 b c=3*m ∨ expected 6 b c=3*m+1 ∨ expected 6 b c=3*m+2 :=
    by unfold m;omega
  rcases hm with hm|hm|hm
  · have h' := hs.upper
    unfold Upper at h'
    exact .inl (six_balanced (by omega) hl (by omega) ⟨m,hm⟩)
  · obtain ⟨K,D,l,u,p,r,P⟩ := extract hw hr hl hm (by decide) (by decide)
    exact .inr ⟨m,K,D,l,K,D,m,l,3,1,first_room P hz hi',by omega⟩
  obtain ⟨K,D,l,u,p,r,P⟩ := extract hw hr hl hm (by decide) (by decide)
  rcases other_room P hz hi' with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩|H
  · have hB := P.hb
    have hM := P.hm
    have hC := P.hc
    have hE := P.he
    have hy : m*(b+c+4)=m*(b+c+2)+2*m := by ring
    exact .inl (Orbit.six_unequal hm h₂ h₃ h₄ h₅ (by omega) (by omega))
  exact .inr ⟨m,K,D,l,K-1,D+1,m+1,l-1,2,3,H,by omega⟩

#print axioms signed_exit
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
