import Test637
namespace RectangularH3.Upper.Paper89
open V24U2
set_option Elab.async false
set_option maxHeartbeats 24500000
set_option maxRecDepth 145000
variable {a b c d n r e : ℕ}

theorem fitNine (ha : 48≤a) (ab : a≤n+1) (hb : 79≤n+1) (up : n≤3*(a-9))
    (hd : d=(a*(n+1)-r+8)/(n+1)+1) (dl : 9≤d) (dh : d≤14) :
    ∃ Y,Fan49.testPartial a n r 8 d ((a*(n+1)-r+8)%(n+1)) 1 0 Y
      (a-(2*d-8)) (d-9) (a-(2*d-8)) (d-9) := by
  obtain ⟨x,sum⟩:=countFan (j:=8) (by omega : 0<n+1) rfl hd rfl
  have cases : d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14:=by omega
  by_cases k:n≤2*(a-9)
  · refine ⟨1,by omega,x,sum,by omega,⟨by omega,by omega⟩,by omega,?_⟩
    rcases cases with h|h|h|h|h|h <;> rw [h] <;> unfold Fan49.row Fan49.quota <;> norm_num <;> omega
  refine ⟨2,by omega,x,sum,by omega,⟨by omega,by omega⟩,by omega,?_⟩
  rcases cases with h|h|h|h|h|h <;> rw [h] <;> unfold Fan49.row Fan49.quota <;> norm_num <;> omega

theorem longNine (ha : 48≤a) (side : 3*(a-9)<b-1)
    (bottom : 6*(a+b-2)≤e) (top : e≤7*(a+b-2)) : Feasible a b e 8 := by
  let d:=(e+8)/b+1
  have low : 6≤(e+8)/b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hi : (e+8)/b<10 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have dl : 7≤d:=by unfold d;omega
  have dh : d≤10:=by unfold d;omega
  by_cases small : d≤8
  · refine transport (j:=8) (d:=d) (n:=a-19) ha (by omega) (by omega) (by omega) rfl
      ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
    · have z:=Nat.mul_le_mul_right (a-19) (show 118≤b-1 by omega)
      have t:=Nat.mul_le_mul_right (a-(8+1)) (show 8*d≤64 by omega)
      omega
    rcases (show d=7 ∨ d=8 by omega) with h|h <;> rw [h] <;> omega
  refine transport (j:=8) (d:=d) (n:=a-10) ha (by omega) (by omega) (by omega) rfl
    ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
  · have z:=Nat.mul_le_mul_right (a-10) (show 118≤b-1 by omega)
    have t:=Nat.mul_le_mul_right (a-(8+1)) (show 8*d≤80 by omega)
    omega
  rcases (show d=9 ∨ d=10 by omega) with h|h <;> rw [h] <;> omega

theorem nine (ha : 48≤a) (ab : a≤b) (hb : 79≤b) (lo : L a b<c)
    (bot : 6*L a b≤deficit a b c) (top : deficit a b c≤7*L a b) :
    ready a b c 8 ∨ partialFan a b c 8 := by
  have ll : L a b+2=a+b:=by unfold L;omega
  obtain ⟨ct,t⟩:=test637 ha ab hb lo bot top
  by_cases k:3*(a-9)<b-1
  · exact .inl ⟨by omega,by omega,longNine ha k (by omega) (by omega),t (by omega)⟩
  right
  cases b with
  | zero=>omega
  | succ n=>
    have eq : expected a (n+1) c+deficit a (n+1) c=a*(n+1):=by unfold deficit at *;omega
    obtain ⟨money,_,_,_,price⟩:=cash637 ha ab hb lo bot top
    have cr : c≤expected a (n+1) c:=by
      apply Nat.le_of_mul_le_mul_right (c:=L a (n+1)) _ (by omega)
      exact (Nat.mul_le_mul_left c (by omega)).trans price
    have q : 8≤(deficit a (n+1) c+8)/(n+1):=(Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have h : (deficit a (n+1) c+8)/(n+1)<14:=(Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    obtain ⟨Y,ok⟩:=fitNine (d:=(deficit a (n+1) c+8)/(n+1)+1) (r:=expected a (n+1) c)
      ha ab hb (by omega) rfl (by omega) (by omega)
    exact ⟨n,rfl,_,_,_,_,_,_,_,_,_,by omega,by omega,ab,by omega,by omega,cr,price,ok,ct⟩
#print axioms nine
end RectangularH3.Upper.Paper89
