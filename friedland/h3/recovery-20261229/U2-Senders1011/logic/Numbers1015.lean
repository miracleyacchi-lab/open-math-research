import Cost1014
namespace U2Bounds
set_option Elab.async false
set_option maxHeartbeats 3200000

/-- The ceiling, strict inequalities, local width, budget, and actual
    global dimensions. These are not claims about the other hit predicates. -/
def Format1015 (a b c R e d m s p w k r x y I O : Nat) : Prop :=
  5≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ 100≤b ∧ 4*a≤b ∧ 7*d≤b ∧
  2≤d ∧ s<m ∧ 2≤s ∧ s<d ∧ 0<d%s ∧ R≤a*b ∧
  R=(a*b*c+(a+b+c-2)-1)/(a+b+c-2) ∧ e=a*b-R ∧ e=a+b-2+d ∧
  e=m*d+s ∧ d*R≤e*(R-c) ∧ Local1013 b d m s p w k r ∧
  Filled1014 R (R-c) m p w k r x y ∧ I=(x-k*y)*w ∧ O=y*r

/-- An obstruction to the two numerical criteria in V24 (11) and (20). -/
def Beyond1015 (a d m s : Nat) : Prop :=
  a-3<s ∧ ∀q:Nat,q*s≤d-s → m-s+1<d-s-q*s

theorem cut1015 {a d m s p w:Nat} (gt:a-3<s)
    (dp:d=(p+1)*s+w) (limit:w<s) (n:m-s+1<w) : Beyond1015 a d m s := by
  refine ⟨gt,?_⟩
  intro q pay
  rw [Nat.add_mul, Nat.one_mul] at dp
  have le:q≤p:=by
    apply Classical.byContradiction
    intro bad
    have z:=Nat.mul_le_mul_right s (show p+1≤q by omega)
    rw [Nat.add_mul,Nat.one_mul] at z
    omega
  have z:=Nat.mul_le_mul_right s le
  omega

theorem examples58 :
    Format1015 7 25482 152482 152829 25545 58 440 25 1 8 3 1 149 49 16 49 ∧
    Format1015 7 25492 152542 152889 25555 58 440 35 0 23 1 12 209 138 1633 1656 := by
  unfold Format1015 Local1013 Filled1014
  constructor <;> decide +kernel

theorem beyond161 :
    Format1015 12 25242 275733 277491 25413 161 157 136 0 25 5 11 1485 273 3000 3003 ∧
      Beyond1015 12 161 157 136 := by
  constructor
  · unfold Format1015 Local1013 Filled1014
    decide +kernel
  exact cut1015 (p:=0) (w:=25) (by decide) (by decide) (by decide) (by decide)

theorem beyond200 :
    Format1015 22 25247 525805 529967 25467 200 127 67 1 66 1 1 1393 1376 1122 1376 ∧
      Beyond1015 22 200 127 67 := by
  constructor
  · unfold Format1015 Local1013 Filled1014
    decide +kernel
  exact cut1015 (p:=1) (w:=66) (by decide) (by decide) (by decide) (by decide)

#print axioms examples58
#print axioms beyond161
#print axioms beyond200
end U2Bounds
