import ShearWall34
/-! Exact width bound for the two final compression profiles.
No finite-width truncation is taken: even the small t split keeps both
long axes as variables. -/
namespace RectangularH3.PencilBudget31

theorem generous_width {a b q t S : Nat} (ht : 10≤t) (ha : 2*t+1≤a) (hq : q+1=3*t)
    (hs : S≤4) (hw : 2*q*a+1 ≤ 8*b+3*q+S) : 10*t+37≤b := by
  let u := t-10
  have hu : u+10=t := by unfold u;omega
  have h : 2*(3*u+29)*(2*u+21)+1 =
      8*(10*(u+10)+37)+3*(3*u+29)+4+12*u*u+153*u+32 := by grind
  rw [hu,show 3*u+29=q by omega,show 2*u+21=2*t+1 by omega] at h
  have hn := Nat.mul_le_mul_left (2*q) ha
  omega

theorem thin_5 {a b c q t S L : Nat}
    (hh : a<q) (ha : a=2*t+1) (hq : q+1=3*t) (hL : L=a+b-2)
    (hc : L<c) (hc3 : c%3=1) (hs : S≤4) (hw : 2*q*a+1 ≤ 5*b+3*q+S)
    (he : 3*a*b+S=q*(L+c)+1) (htail : L+S<3*t*(t-1)) :
    4*t-1≤b ∧ 12*(t-2)+6*((t-2)%2)+54≤L+4*S := by
  by_cases ht : 10≤t
  · have h := generous_width ht (show 2*t+1≤a by omega) hq hs (by omega : 2*q*a+1 ≤ 8*b+3*q+S)
    omega
  have h : t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  rcases h with h|h|h|h|h|h|h
  · rw [show a=7 by omega,show q=8 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=9 by omega,show q=11 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=11 by omega,show q=14 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=13 by omega,show q=17 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=15 by omega,show q=20 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=17 by omega,show q=23 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=19 by omega,show q=26 by omega] at he
    rw [h] at htail
    omega

theorem thin_8 {a b c q t S L : Nat}
    (hh : a<q) (ha : a=2*t+2) (hq : q+1=3*t) (hL : L=a+b-2)
    (hc : L<c) (hc3 : c%3=1) (hs : S≤4) (hw : 2*q*a+1 ≤ 8*b+3*q+S)
    (he : 3*a*b+S=q*(L+c)+1) (htail : L+S<3*t*(t-1)) :
    4*t-1≤b ∧ 12*(t-3)+6*((t-3)%2)+33≤L+4*S := by
  by_cases ht : 10≤t
  · have h := generous_width ht (show 2*t+1≤a by omega) hq hs (by omega : 2*q*a+1 ≤ 8*b+3*q+S)
    omega
  have h : t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  rcases h with h|h|h|h|h|h
  · rw [show a=10 by omega,show q=11 by omega] at he
    rw [h] at htail
    have hu : c/3=11 ∨ c/3=12 := by omega
    rcases hu with hu|hu <;> omega
  · rw [show a=12 by omega,show q=14 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=14 by omega,show q=17 by omega] at he
    rw [h] at htail
    have eu : 25*(b-2*(c/3))+S=c/3+222 := by omega
    by_cases hu : c/3<28
    · have hm : 10≤b-2*(c/3) := by omega
      omega
    omega
  · rw [show a=16 by omega,show q=20 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=18 by omega,show q=23 by omega] at he
    rw [h] at htail
    omega
  · rw [show a=20 by omega,show q=26 by omega] at he
    rw [h] at htail
    omega

#print axioms generous_width
#print axioms thin_5
#print axioms thin_8
end RectangularH3.PencilBudget31
