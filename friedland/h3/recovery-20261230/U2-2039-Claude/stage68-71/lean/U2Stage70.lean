import U2Stage69
namespace RectangularH3.U2Jan
open Backwards107 Backwards107.YearEnd Reduction980
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
variable {a b c r e l:ℕ}

/-- A single upper endpoint suffices for both polynomial inequalities. -/
theorem endpoint70 (V M q:ℕ) (sum:r+e=V) (pos:0<q) (cap:q*e≤M)
    (el:l≤e) (hi:e≤4*l) (he:e≤r)
    (dec1:2*(q*e+M)≤q*(V+9*l)) (dec2:q*(V+l)≤2*(q*e+M))
    (left:q*M*(V+9*l)≤2*M*M+4*q*q*V*l)
    (right:2*M*M+q*q*V*l≤q*M*(V+l)) :
    e*l≤(r-e)*(4*l-e) ∧ e*e≤r*(e-l):=by
  zify [el,hi,he] at sum pos cap dec1 dec2 left right ⊢
  have sm:(V:ℤ)=r+e:=by omega
  have diff:0≤(M:ℤ)-q*e:=by omega
  have q2:=mul_pos pos pos
  constructor
  · apply le_of_mul_le_mul_left _ q2
    have bound:=mul_nonneg diff (sub_nonneg.mpr dec1)
    rw [sm] at bound left
    nlinarith only [bound,left]
  apply le_of_mul_le_mul_left _ q2
  have bound:=mul_nonneg diff (sub_nonneg.mpr dec2)
  rw [sm] at bound right
  nlinarith only [bound,right]

def Seven70 (b e:ℕ):Prop:=
  2*e≤5*b ∨ (68≤b ∧ 50*e≤129*b) ∨ (97≤b ∧ 50*e≤129*b+200)

theorem sevenPrice70 (hb:57≤b) (lo:2*b+16≤e) (hi:Seven70 b e)
    (vol:r+e=7*b) (form:l=b+5):
    e*l≤(r-e)*(4*l-e) ∧ e*e≤r*(e-l):=by
  subst l
  rcases hi with hi|⟨ht,hi⟩|⟨ht,hi⟩
  · apply endpoint70 (7*b) (5*b) 2 vol (by decide) hi (by omega) (by omega) (by omega) (by omega) (by omega)
    · nlinarith only [Nat.zero_le (b*b),Nat.zero_le b]
    nlinarith only [Nat.mul_le_mul_right b hb,Nat.zero_le b]
  · apply endpoint70 (7*b) (129*b) 50 vol (by decide) hi (by omega) (by omega) (by omega) (by omega) (by omega)
    · nlinarith only [Nat.zero_le (b*b),Nat.zero_le b]
    nlinarith only [Nat.mul_le_mul_right b ht,Nat.zero_le b]
  apply endpoint70 (7*b) (129*b+200) 50 vol (by decide) hi (by omega) (by omega) (by omega) (by omega) (by omega)
  · nlinarith only [Nat.mul_le_mul_right b ht,ht]
  nlinarith only [Nat.mul_le_mul_right b ht,ht]

theorem eightPrice70 (hb:57≤b) (lo:2*(b+6)≤e) (hi:16*e≤45*b+96)
    (vol:r+e=8*b) (form:l=b+6):
    e*l≤(r-e)*(4*l-e) ∧ e*e≤r*(e-l):=by
  subst l
  apply endpoint70 (8*b) (45*b+96) 16 vol (by decide) hi (by omega) (by omega) (by omega) (by omega) (by omega)
  · nlinarith only [Nat.mul_le_mul_right b hb,hb]
  nlinarith only [Nat.mul_le_mul_right b hb,hb]

theorem seven70 (st:Strict 7 b c) (hb:57≤b) (edge:L 7 b<c)
    (lo:2*b+16≤deficit 7 b c) (hi:Seven70 b (deficit 7 b c)):
    GridSpan 7 b c (expected 7 b c):=by
  have hl:L 7 b=b+5:=by unfold L;omega
  obtain ⟨vol,_,_⟩:=Reduction980.volume (c:=c) st.first st.ordered₁ (by omega)
  obtain ⟨x,y⟩:=sevenPrice70 hb lo hi vol hl
  unfold Seven70 at hi
  exact grid69 st (by omega) (by omega) hb edge (by omega) (by omega) (fun _=>lo)
    (.inl ⟨by omega,by omega⟩) (.inr x) y

theorem eight70 (st:Strict 8 b c) (hb:57≤b) (edge:L 8 b<c)
    (lo:2*L 8 b≤deficit 8 b c) (hi:16*deficit 8 b c≤45*b+96):
    GridSpan 8 b c (expected 8 b c):=by
  have hl:L 8 b=b+6:=by unfold L;omega
  obtain ⟨vol,_,_⟩:=Reduction980.volume (c:=c) st.first st.ordered₁ (by omega)
  obtain ⟨x,y⟩:=eightPrice70 hb (by omega) hi vol hl
  have sz:Short69 (L 8 b) (deficit 8 b c):=by unfold Short69;omega
  exact grid69 st (by omega) (by omega) hb edge lo (by omega) (by omega) sz (.inr x) y
#print axioms endpoint70
#print axioms seven70
#print axioms eight70
end RectangularH3.U2Jan
