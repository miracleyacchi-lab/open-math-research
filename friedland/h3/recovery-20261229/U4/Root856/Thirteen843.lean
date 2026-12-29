import Finance842
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 165000
variable {a b c l e j h : ℕ}

def ledger843 : Prop := ∀ n:ℕ,n<35 → Mini.Next.cases n=true

theorem row843 (all:ledger843) (ha:48≤a) (aa:a≤108) (lp:146≤l) (lt:l≤215)
    (hj:j=15 ∨ j=16) : Mini.Next.row a l j=true := by
  have ok:=all ((l-146)/2) (by omega)
  rw [Mini.Next.cases,Bool.and_eq_true] at ok
  have page:Mini.Next.piece ((l-146)/2) j=true:=by
    rcases hj with rfl|rfl
    · exact ok.1
    exact ok.2
  unfold Mini.Next.piece at page
  have s:=List.all_eq_true.mp page ((l-146)%2) (List.mem_range.mpr (by omega))
  rw [show 146+2*((l-146)/2)+(l-146)%2=l by omega] at s
  unfold Mini.Next.page at s
  have u:=List.all_eq_true.mp s (a-48) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel ha] at u

theorem build843 (all:ledger843) (T:Table809 a b c l e j) (w:Within 13 j a b l e h)
    (aa:a≤108) (bb:b≤169) (lp:146≤l) (lt:l≤215)
    (hj:j=15 ∨ j=16) (later:j=16 → 172≤l) (lo:13*l≤e+72)
    (cc:2*l<c+54) (cut:(j+1)*(j+2)+l/11+1≤h)
    (peak:e≤(if 172≤l then 14*l-73 else 13*l+(l-146)/2))
    (bad:¬GridSpan a b c (expected a b c)) : Windows.funded a b e j := by
  have ok:=row843 all T.ha aa lp lt hj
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
  have fl:Mini.Next.start a b l j≤h:=by
    have v:=w.eq
    unfold Mini.Next.start
    exact max_le cut (by have:=le_min peak spare;omega)
  have hh:=w.ceil
  simp only [Mini.Next.row,Bool.or_eq_true,decide_eq_true_eq,show l+2-a=b by omega] at ok
  have walk:=ok.resolve_left (by omega)
  have dj:j+1≤(e+j)/b+1:=by
    have z:j≤(e+j)/b:=(Nat.le_div_iff_mul_le (by omega:0<b)).mpr
      (by rcases hj with rfl|rfl <;> omega)
    omega
  exact walk841 T w fl hh dj bad 10 (by omega) walk

theorem thirteen843 (all:ledger843) (ha:48≤a) (ab:a≤b) (edge:L a b+5≤c)
    (aa:a≤108) (bb:b≤169) (lt:L a b≤215)
    (w:3*13*(a-20)≤(a-3*13)*b+216) (miss:13*13≤L a b+3*13+12)
    (cc:2*L a b<c+54) (big:8*L a b<deficit a b c)
    (lo:13*L a b≤deficit a b c+72) (hi:deficit a b c+72<14*L a b)
    (lastc:c=expected a b c*L a b/deficit a b c) :
    GridSpan a b c (expected a b c) := by
  by_contra bad
  have ll:L a b+2=a+b:=by unfold L;omega
  have past:=left784 ha ab (by omega) big bad
  have u:=(limit784 (s:=13) (by decide) (by decide) (by omega) lo hi past).1
  have lp:146≤L a b:=by omega
  obtain ⟨j,h,hj,eq,fl,hh,cut,late,peak⟩:=select842 lp lt lo hi past
  have z:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>t*c) z]
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  have core:Within 13 j a b (L a b) (deficit a b c) h:=⟨ab,by omega,w,miss,ll,eq,fl,hh⟩
  have record:Table809 a b c (L a b) (deficit a b c) j:=
    ⟨ha,ab,edge,big,by omega,by omega,rfl,rfl,lastc,by omega,price⟩
  have plan:=build843 all record core aa bb lp lt hj late lo cc cut peak bad
  obtain ⟨pay,small⟩:=ready842 lp lt cc lo hi price hj eq cut
  exact bad (plan705 (j:=j) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) plan pay small)
#print axioms thirteen843
end RectangularH3.Upper.Ridge.Fine
