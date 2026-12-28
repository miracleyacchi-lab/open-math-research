import Test640
namespace RectangularH3.Upper.Paper89
open V24U2
set_option Elab.async false
set_option maxHeartbeats 24500000
set_option maxRecDepth 145000
variable {a b c d n r e : ℕ}

theorem fitTen (ha : 48≤a) (ab : a≤n+1) (hb : 120≤n+1) (up : n≤4*(a-10))
    (hd : d=(a*(n+1)-r+9)/(n+1)+1) (dl : 10≤d) (dh : d≤16) :
    ∃ Y,Fan49.testPartial a n r 9 d ((a*(n+1)-r+9)%(n+1)) 1 0 Y
      (a-(2*d-9)) (d-10) (a-(2*d-9)) (d-10) := by
  obtain ⟨x,sum⟩:=countFan (j:=9) (by omega : 0<n+1) rfl hd rfl
  have cases : d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16:=by omega
  by_cases k:n≤2*(a-10)
  · refine ⟨1,by omega,x,sum,by omega,⟨by omega,by omega⟩,by omega,?_⟩
    rcases cases with h|h|h|h|h|h|h <;> rw [h] <;> unfold Fan49.row Fan49.quota <;> norm_num <;> omega
  by_cases k2:n≤3*(a-10)
  · refine ⟨2,by omega,x,sum,by omega,⟨by omega,by omega⟩,by omega,?_⟩
    rcases cases with h|h|h|h|h|h|h <;> rw [h] <;> unfold Fan49.row Fan49.quota <;> norm_num <;> omega


  refine ⟨3,by omega,x,sum,by omega,⟨by omega,by omega⟩,by omega,?_⟩
  rcases cases with h|h|h|h|h|h|h <;> rw [h] <;> unfold Fan49.row Fan49.quota <;> norm_num <;> omega

theorem longTen (ha : 48≤a) (hb : 120≤b) (side : 3*(a-10)<b-1)
    (bottom : 7*(a+b-2)≤e) (top : e≤8*(a+b-2)) : Feasible a b e 9 := by
  let d:=(e+9)/b+1
  have low : 7≤(e+9)/b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hi : (e+9)/b<12 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have dl : 8≤d:=by unfold d;omega
  have dh : d≤12:=by unfold d;omega
  by_cases small : d≤9
  · have sb : 150≤b-1:=by
      have h : (e+9)/b<9:=by unfold d at small;omega
      have :=(Nat.div_lt_iff_lt_mul (by omega : 0<b)).mp h
      omega
    refine transport (j:=9) (d:=d) (n:=a-22) ha (by omega) (by omega) (by omega) rfl
      ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
    · have z:=Nat.mul_le_mul_right (a-22) sb
      have t:=Nat.mul_le_mul_right (a-(9+1)) (show 9*d≤81 by omega)
      omega
    rcases (show d=8 ∨ d=9 by omega) with h|h <;> rw [h] <;> omega
  refine transport (j:=9) (d:=d) (n:=a-12) ha (by omega) (by omega) (by omega) rfl
    ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
  · have z:=Nat.mul_le_mul_right (a-12) (show 119≤b-1 by omega)
    have t:=Nat.mul_le_mul_right (a-(9+1)) (show 9*d≤108 by omega)
    omega
  rcases (show d=10 ∨ d=11 ∨ d=12 by omega) with h|h|h <;> rw [h] <;> omega

theorem ten (ha : 48≤a) (ab : a≤b) (hb : 120≤b) (lo : L a b<c)
    (bot : 7*L a b≤deficit a b c) (top : deficit a b c≤8*L a b) :
    ready a b c 9 ∨ partialFan a b c 9 := by
  have ll : L a b+2=a+b:=by unfold L;omega
  obtain ⟨ct,t⟩:=test640 ha ab hb lo bot top
  by_cases k:3*(a-10)<b-1 ∧ 129≤b
  · exact .inl ⟨by omega,by omega,longTen ha hb k.1 (by omega) (by omega),t (by omega)⟩
  right
  cases b with
  | zero=>omega
  | succ n=>
    have eq : expected a (n+1) c+deficit a (n+1) c=a*(n+1):=by unfold deficit at *;omega
    obtain ⟨money,_,_,_,price⟩:=cash640 ha ab hb lo bot top
    have cr : c≤expected a (n+1) c:=by
      apply Nat.le_of_mul_le_mul_right (c:=L a (n+1)) _ (by omega)
      exact (Nat.mul_le_mul_left c (by omega)).trans price
    have q : 9≤(deficit a (n+1) c+9)/(n+1):=(Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have h : (deficit a (n+1) c+9)/(n+1)<16:=(Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    obtain ⟨Y,ok⟩:=fitTen (d:=(deficit a (n+1) c+9)/(n+1)+1) (r:=expected a (n+1) c)
      ha ab hb (by omega) rfl (by omega) (by omega)
    exact ⟨n,rfl,_,_,_,_,_,_,_,_,_,by omega,by omega,ab,by omega,by omega,cr,price,ok,ct⟩
#print axioms ten
end RectangularH3.Upper.Paper89
