import Plan747
import Price748
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

/-- Use a shift of 60 only for the choice of the number of marks.
    The lower bound is on the unshifted deficit. -/
theorem big749 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:1000*L a b≤deficit a b c) :
    GridSpan a b c (expected a b c) := by
  by_contra bad
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  have p:=pin742 st ha edge (by omega) bad
  let q:=deficit a b c/L a b
  have hq:1000≤q:=(Nat.le_div_iff_mul_le lp).mpr big
  have hq2:q*q≤L a b+q+12:=by
    have h:q*(q-1)≤L a b+12:=p.1.2.2.1
    rw [Nat.mul_sub,Nat.mul_one] at h;omega
  have cc:2*L a b≤c+54:=by
    by_contra! hc
    have v:=p.2.2.2.2.2.2.1 hc.le
    unfold lowerBox742 at v
    have z:=Nat.mul_le_mul_left q hq
    omega
  let s:=(deficit a b c+60)/L a b
  have qs:q≤s:=Nat.div_le_div_right (by omega)
  have hi:deficit a b c+60<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have lo:s*L a b≤deficit a b c+60:=Nat.div_mul_le_self _ _
  have orig:deficit a b c<(q+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have sl:s<q+2:=(Nat.div_lt_iff_lt_mul lp).mpr
    (by nlinarith only [orig,show 60≤L a b by omega])
  have hs:1000≤s:=by omega
  have miss:s*s≤L a b+3*s+12:=by
    have t:=Nat.mul_le_mul (show s≤q+1 by omega) (show s≤q+1 by omega)
    nlinarith only [t,hq2,show s≤q+1 by omega,qs]
  have up:a≤22*s:=by have h:a<21*(q+1):=p.1.2.1;omega
  have wide:b<4*((s+5)*(s+5)):=
    lt_of_lt_of_le p.2.1 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega)))
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  have fit:=size739 ha ab ll cc lo eq price
  obtain ⟨low,sq,large⟩:=width747 hs up ll wide miss
  obtain ⟨j,ch⟩:=select747 s (L a b) b (deficit a b c)
  have hj:j=s+2 ∨ j=s+3:=ch.imp And.left And.left
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ lp
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  exact bad (plan705 (j:=j) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) (plan747 hs fit ab up ll lo (by omega) sq low large ch)
    (pay748 hs miss cc big hi hj) (screen748 hs miss (by omega) cc big hi price ch))

def finite749 (a b c : ℕ) := box742 a b c ∧ deficit a b c<1000*L a b

theorem cap749 (ha:48≤a) (ab:a≤b) (p:finite749 a b c) :
    a≤20999 ∧ b≤4032063 ∧ c≤89167319 := by
  have ll:L a b+2=a+b:=by unfold L;omega
  have t:deficit a b c/L a b<1000:=(Nat.div_lt_iff_lt_mul (by omega : 0<L a b)).mpr p.2
  have ap:=p.1.1.2.1
  have bp:=p.1.2.1
  have top:=p.1.2.2.1
  have z:=Nat.mul_le_mul (show deficit a b c/L a b+5≤1004 by omega)
    (show deficit a b c/L a b+5≤1004 by omega)
  omega

def final749 (P : Scope) : Scope := fun a b c=>P a b c ∧ finite749 a b c

theorem reduced749 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final749 P) := by
  refine (reduced742 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨⟨p.1.1,p.1.2.1⟩,p.2⟩
  intro w a b c st p lo gap ha nh hard
  rcases lt_or_ge (deficit a b c) (1000*L a b) with h|h
  · exact w st ⟨⟨p.1.1,p.1.2,h⟩,p.2⟩ lo gap ha nh hard
  exact big749 st ha lo h

theorem official749 : RootPortFourth198 (fun a b c => ¬finite749 a b c) := by
  apply (reduced749 _).mpr
  intro a b c _ p
  exact (p.1.1 p.1.2).elim
#print axioms big749
#print axioms cap749
#print axioms reduced749
#print axioms official749
end RectangularH3.Upper.Ridge
