import Rate708
import Lookup707
import Table706
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 140000
variable {a b c e l : ℕ}

theorem length709 (ha:48≤a) (ab:a≤b) (lo:L a b<c) (big:6*L a b<deficit a b c)
    (hi:deficit a b c≤7*L a b) :
    11*L a b≤5*c ∧ 17*L a b≤expected a b c ∧
    expected a b c+deficit a b c=a*b ∧ c*deficit a b c≤expected a b c*L a b := by
  have ll : L a b+2=a+b:=by unfold L;omega
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  obtain ⟨s,t⟩:=rawVolume (by omega) ab lo.le
  have z:=congrArg (fun i=>c*i) eq
  have area : 24*L a b≤a*b:=by
    have v:=Nat.zero_le ((a-48)*(b-48))
    zify [ha,show 48≤b by omega] at v
    nlinarith only [v,ll,ha,ab]
  have money : 17*L a b≤expected a b c:=by omega
  refine ⟨?_,money,eq,by nlinarith only [z,s]⟩
  by_contra! bad
  have bot:=Nat.mul_le_mul_right (L a b) money
  have cost:=Nat.mul_le_mul_left c hi
  have bot':=Nat.mul_le_mul_right (L a b) (show 94≤L a b by omega)
  have bound:=Nat.mul_le_mul_right (L a b) bad.le
  nlinarith only [t,z,cost,bot,bot',bound,bad,show 94≤L a b by omega]

theorem nine709 (hl:94≤l) (he:6*l≤e) (hi:e≤7*l) (hc:11*l≤5*c) :
    pay700 l e c 8 := by
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · have z:=Nat.mul_le_mul_left e hi
    have y:=Nat.mul_le_mul_left l he
    zify [show l≤e by omega] at z y ⊢
    nlinarith only [z,y,Nat.zero_le (l*l)]
  · exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem sevenTop709 (ha:48≤a) (ab:a≤b) (hb:b≤78)
    (lo:L a b<c) (big:6*L a b<deficit a b c) (hi:deficit a b c≤7*L a b)
    (top:c=expected a b c*L a b/deficit a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨hc,money,eq,price⟩:=length709 ha ab lo big hi
  have ll : L a b+2=a+b:=by unfold L;omega
  have hl : 94≤L a b:=by omega
  rcases lookup707 ha ab hb big hi with small|⟨⟨ticket,test⟩,screen⟩
  · exact plan705 (j:=8) (by omega) ab (by omega) (by omega) (by decide) (by omega)
      (by omega) (by omega) (spend654 small) (nine709 hl big.le hi hc) (six708 hl big.le hi hc price)
  rw [show a*b-deficit a b c=expected a b c by omega,←top] at test screen
  exact plan705 (j:=7) (by omega) ab (by omega) (by omega) (by decide) (by omega)
    (by omega) (by omega) (spend654 ticket) test screen

theorem top709 (ha:48≤a) (ab:a≤b) (lo:L a b<c) (big:6*L a b<deficit a b c) :
    c≤expected a b c*L a b/deficit a b c ∧
    expected a b (expected a b c*L a b/deficit a b c)=expected a b c := by
  have ll : L a b+2=a+b:=by unfold L;omega
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have rl:0<expected a b c:=by
    have h:=(rawVolume (by omega) ab lo.le).1
    by_contra! bad
    rw [show expected a b c=0 by omega,Nat.zero_mul] at h
    exact absurd h (not_le.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
  let x:=expected a b c*L a b/deficit a b c
  have dv : 0<deficit a b c:=by omega
  have first:=(critical_plateau (a:=a) (b:=b) (c:=c) (by omega) rl (by omega) (by omega)).mp rfl
  have base : c≤x:=(Nat.le_div_iff_mul_le dv).mpr (by rw [Nat.mul_comm];exact first.2)
  refine ⟨base,(critical_plateau (by omega) rl (by omega) (by omega)).mpr ⟨first.1.trans_le
    (Nat.mul_le_mul_left _ base),?_⟩⟩
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le dv).mp le_rfl

theorem seven709 (st:Strict a b c) (ha:48≤a) (lo:L a b<c) (big:6*L a b<deficit a b c)
    (hi:deficit a b c≤7*L a b) : GridSpan a b c (expected a b c) := by
  by_cases hb:79≤b
  · exact actualHighGrid668 a b c st ha lo big.le (.inl ⟨hb,hi⟩)
  have ab:=st.ordered₁
  obtain ⟨le,eq⟩:=top709 ha ab lo big
  let x:=expected a b c*L a b/deficit a b c
  have ex : deficit a b x=deficit a b c:=by unfold deficit;rw [eq]
  have xtop : x=expected a b x*L a b/deficit a b x:=by rw [eq,ex]
  have paid:=sevenTop709 ha ab (by omega) (lo.trans_le le) (by rw [ex];exact big) (by rw [ex];exact hi) xtop
  exact grid_on_smaller_critical_plateau le eq.symm (complex_of_grid paid)

def final709 (P : Scope) : Scope := fun a b c => final706 P a b c ∧ 7*L a b<deficit a b c
theorem reduced709 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final709 P) := by
  refine (reduced706 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  have z : still P a b c:=p.1.1.1.1.1.1.1
  have big : 6*L a b<deficit a b c:=z.1.1.1.2
  rcases le_or_gt (deficit a b c) (7*L a b) with hi|hi
  · exact seven709 st ha (by omega) big hi
  exact w st ⟨⟨p.1,hi⟩,p.2⟩ lo gap ha nh hard
#print axioms seven709
#print axioms reduced709
end RectangularH3.Upper.Ridge
