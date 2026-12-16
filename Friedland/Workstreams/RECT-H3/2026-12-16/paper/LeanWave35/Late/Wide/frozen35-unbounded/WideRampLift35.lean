import WideRamp35
import WideRampData35
import WideHeight34

/-! Grow a diagonal ramp first, then increase its first dimension by
the required multiple of the denominator. -/
namespace RectangularH3.Wide29
open Split26
variable {a b q p r k : ℕ}

theorem ramp_anchor (hq : q=3 ∨ q=4) (hp : q≤p)
    (hl : 2*p<q*a) (hb : 3*p≤q*b+3)
    (he : p=r+q*q*k) (e : Elbow q) (row : RampData.Entry q r (a%q)) :
    ∃ w y : ℕ, w≤b ∧ (q*a-p)*w=p*(a-2)+q*(p+y) ∧
      NatRealized a q w p 0 y 0 := by
  obtain ⟨i,w,y,u,v,h,g,h₁,h₂⟩ := row
  obtain ⟨hi,hr,ht,hw,hb',hp',hf,hm,hs,hc⟩ := h
  have hq' : 0<q := by omega
  have h₀ : Ramp q i r w y u v := ⟨hm,hs,hc,route_sound small_realized g,
    route_sound small_realized h₁,route_sound small_realized h₂⟩
  obtain ⟨Y,U,V,G⟩ := h₀.grow e k
  rw [←he] at G
  let I := i+2*q*k
  let W := w+3*q*k
  have H : Ramp q I p W Y U V := G
  obtain ⟨j,hj⟩ : ∃ j, a=I+q*j := by
    refine ⟨(a-I)/q,?_⟩
    unfold I
    rcases hq with rfl|rfl <;> omega
  have hW : W≤b := by unfold W;rcases hq with rfl|rfl <;> omega
  have hI : 2≤I := by unfold I;omega
  have hQ : q≤W := by unfold W;omega
  have hP : p≤q*I := by unfold I;rcases hq with rfl|rfl <;> omega
  let D := W*q-p
  have hd : D+p=W*q := by unfold D W;rcases hq with rfl|rfl <;> omega
  have hD : q≤D := by unfold D W;rcases hq with rfl|rfl <;> omega
  have F := raise_height hq' hQ hp hd hD H.main j
  have J := lifted_cost hI hP hd (H.budget hI hP) j
  rw [←hj] at F J
  exact ⟨W,Y+D*j,hW,J,F⟩

#print axioms ramp_anchor
end RectangularH3.Wide29
