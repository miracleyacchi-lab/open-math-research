import Finance835
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 165000
variable {a b c l e j h : ℕ}

def ledger836 : Prop := ∀ n:ℕ,n<11 → Mini.Band.cases n=true

theorem row836 (all:ledger836) (ha:48≤a) (aa:a≤108) (lp:172≤l) (lt:l≤215)
    (hj:j=16 ∨ j=17) : Mini.Band.row a l j=true := by
  have ok:=all ((l-172)/4) (by omega)
  rw [Mini.Band.cases,Bool.and_eq_true] at ok
  have page:Mini.Band.piece ((l-172)/4) j=true:=by
    rcases hj with rfl|rfl
    · exact ok.1
    exact ok.2
  unfold Mini.Band.piece at page
  have s:=List.all_eq_true.mp page ((l-172)%4) (List.mem_range.mpr (by omega))
  rw [show 172+4*((l-172)/4)+(l-172)%4=l by omega] at s
  unfold Mini.Band.page at s
  have u:=List.all_eq_true.mp s (a-48) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel ha] at u

theorem build836 (all:ledger836) (T:Table809 a b c l e j) (w:Within 14 j a b l e h)
    (aa:a≤108) (bb:b≤169) (lp:172≤l) (lt:l≤215)
    (hj:j=16 ∨ j=17) (later:j=17 → 200≤l) (lo:14*l≤e+72)
    (cc:2*l<c+54) (cut:(j+1)*(j+2)+l/12+1≤h)
    (peak:e≤(if 200≤l then 15*l-73 else 14*l+(l-172)/2))
    (bad:¬GridSpan a b c (expected a b c)) : Windows.funded a b e j := by
  have ok:=row836 all T.ha aa lp lt hj
  have ll:=w.ll
  have ab:=T.ab
  have ha:=T.ha
  have price:=T.price
  have ed:=T.ee
  have big:=T.big
  have eq:expected a b c+e=a*b:=by unfold deficit at ed;omega
  have spare:e≤a*b*l/(3*l-53):=by
    apply (Nat.le_div_iff_mul_le (by omega:0<3*l-53)).mpr
    have h1:=Nat.mul_le_mul_left e (show 3*l-53≤c+l by omega)
    nlinarith only [h1,price,congrArg (fun t=>t*l) eq]
  have fl:Mini.Band.start a b l j≤h:=by
    have v:=w.eq
    unfold Mini.Band.start
    exact max_le cut (by have:=le_min peak spare;omega)
  have hh:=w.ceil
  simp only [Mini.Band.row,Bool.or_eq_true,decide_eq_true_eq,show l+2-a=b by omega] at ok
  have walk:=ok.resolve_left (by omega)
  have dj:j+1≤(e+j)/b+1:=by
    have z:j≤(e+j)/b:=(Nat.le_div_iff_mul_le (by omega:0<b)).mpr
      (by rcases hj with rfl|rfl <;> omega)
    omega
  exact walk834 T w fl hh dj bad 10 walk

theorem fourteen836 (all:ledger836) (ha:48≤a) (ab:a≤b) (edge:L a b+5≤c)
    (aa:a≤108) (bb:b≤169) (lt:L a b≤215)
    (w:3*14*(a-20)≤(a-3*14)*b+216) (miss:14*14≤L a b+3*14+12)
    (cc:2*L a b<c+54) (big:8*L a b<deficit a b c)
    (lo:14*L a b≤deficit a b c+72) (hi:deficit a b c+72<15*L a b)
    (lastc:c=expected a b c*L a b/deficit a b c) :
    GridSpan a b c (expected a b c) := by
  by_contra bad
  have ll:L a b+2=a+b:=by unfold L;omega
  have past:=left784 ha ab (by omega) big bad
  have u:=(limit784 (s:=14) (by decide) (by decide) (by omega) lo hi past).1
  have lp:172≤L a b:=by omega
  obtain ⟨j,h,hj,eq,fl,hh,cut,late,peak⟩:=select835 lp lt lo hi past
  have z:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>t*c) z]
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  have core:Within 14 j a b (L a b) (deficit a b c) h:=⟨ab,by omega,w,miss,ll,eq,fl,hh⟩
  have record:Table809 a b c (L a b) (deficit a b c) j:=
    ⟨ha,ab,edge,big,by omega,by omega,rfl,rfl,lastc,by omega,price⟩
  have plan:=build836 all record core aa bb lp lt hj late lo cc cut peak bad
  obtain ⟨pay,small⟩:=ready835 lp lt cc lo hi price hj eq cut
  exact bad (plan705 (j:=j) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) plan pay small)
#print axioms fourteen836
end RectangularH3.Upper.Ridge.Fine
