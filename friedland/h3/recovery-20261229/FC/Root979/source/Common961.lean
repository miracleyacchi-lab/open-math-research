import Upper957
import FC959
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
open FCCheck

theorem rankBounds (h:Need a b c) (lo:x≤c) (hi:c≤z) :
    rk a b x≤expected a b c ∧ expected a b c≤rk a b z ∧
    rk a b x/a≤expected a b c/a ∧ expected a b c/a≤rk a b z/a ∧
    (expected a b c*(a+b-2+c)-a*b*c)/a+1≤slack a b x z := by
  have ha:=h.minA
  have hb:=h.wide
  have ll:L a b+2=a+b:=by unfold L;omega
  have e:=h.low
  obtain ⟨eq,_,_,_,_,vol⟩:=facts h
  have eqc:rk a b c=expected a b c:=by unfold rk;change a*b-a*b*L a b/(c+L a b)=_;omega
  have m:rk a b x≤expected a b c:=by
    have q:a*b*L a b/(c+L a b)≤a*b*L a b/(x+L a b):=Nat.div_le_div_left (Nat.add_le_add_right lo _) (by omega)
    change a*b-a*b*L a b/(x+L a b)≤_
    omega
  have M:expected a b c≤rk a b z:=by
    have q:a*b*L a b/(z+L a b)≤a*b*L a b/(c+L a b):=Nat.div_le_div_left (Nat.add_le_add_right hi _) (by omega)
    change _≤a*b-a*b*L a b/(z+L a b)
    omega
  refine ⟨m,M,Nat.div_le_div_right m,Nat.div_le_div_right M,?_⟩
  unfold slack
  dsimp only
  split
  next u =>
    have cz:c=z:=by omega
    subst z
    have xc:x=c:=by omega
    subst x
    rw [eqc]
  next =>
    have q:=(rawVolume (by omega:19≤a) (by omega:a≤b) (show L a b≤c by omega)).2
    rw [Nat.add_comm c (L a b),show c*a*b=a*b*c by ring] at q
    exact Nat.succ_le_succ (Nat.div_le_div_right (show expected a b c*(L a b+c)-a*b*c≤L a b+z-1 by omega))

theorem firstStep (h:Need a b c) (lo:x≤c) (hi:c≤z) (ok:initial a b x z=true) : False := by
  obtain ⟨m,_,_,M,_⟩:=rankBounds h lo hi
  have d:=h.mid
  have up:=h.maxR
  have out:=h.outer
  unfold L at out
  unfold initial at ok
  have p:=of_decide_eq_true ok
  omega

theorem freeStep (h:Need a b c) (lo:x≤c) (hi:c≤z) (ok:FCCheck.free a b x z=true) : False := by
  obtain ⟨u,v,m,M,S⟩:=rankBounds h lo hi
  have ha:=h.minA
  have hb:=h.wide
  have hc:=h.low
  unfold FCCheck.free at ok
  dsimp only at ok
  obtain ⟨hq,p,k,base,cell,cash⟩:=of_decide_eq_true ok
  have q:2*rk a b x/a-b≤2*expected a b c/a-b:=
    Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.mul_le_mul_left 2 u)) b
  have K:2*expected a b c/a-b+1≤2*rk a b z/a-b+1:=
    Nat.succ_le_succ (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.mul_le_mul_left 2 v)) b)
  apply h.physical
  refine .inr (.inr ?_)
  unfold V24Central.freeTest48 V24Central.cap28
  dsimp only
  rw [show 2*expected a b c/a+1-b=2*expected a b c/a-b+1 by omega]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,.inl ?_,.inl ?_,?_⟩
  · exact (show 2*b+(c-L a b)+a≤2*b+(z-L a b)+a by omega).trans
      (base.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul m q)))
  · exact le_trans (by omega : expected a b c-b-(2*expected a b c/a-b)≤rk a b z-b-(2*rk a b x/a-b))
      (cell.trans (Nat.mul_le_mul (by omega) (by omega)))
  have r:=Nat.mul_le_mul
    (show c-b-(2*expected a b c/a-b)-1≤z-b-(2*rk a b x/a-b)-1 by omega) K
  unfold L at *
  omega

theorem splitStep (h:Need a b c) (lo:x≤c) (hi:c≤z) (ok:splitC a b x z=true) : False := by
  obtain ⟨_,_,m,M,_⟩:=rankBounds h lo hi
  have ha:=h.minA
  have hb:=h.wide
  have hc:=h.low
  unfold splitC at ok
  dsimp only at ok
  obtain ⟨p,k,t,cap,room⟩:=of_decide_eq_true ok
  let d:=2*(expected a b c/a)-b
  have dn:2*(rk a b x/a)-b≤d:=by unfold d;omega
  have up:d≤2*(rk a b z/a)-b:=by unfold d;omega
  have div:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 dn) m
  have v:=Nat.mul_le_mul (Nat.mul_le_mul_left 4 up)
    (show max (a+b-2+(c-L a b)-b-d) (2*(expected a b c/a)+2-b)≤
      max (z-b-(2*(rk a b x/a)-b)) (2*(rk a b z/a)-b+2) by unfold d L; unfold L at hc; omega)
  apply h.shared
  refine .inr ?_
  unfold H3Split28.Ready H3Split28.Fits
  dsimp only
  unfold d L at *
  exact ⟨by omega,by omega,k,by omega,by omega,by omega,by omega,by omega⟩
#print axioms freeStep
#print axioms splitStep
end RectangularH3.Upper.Ridge.FC
