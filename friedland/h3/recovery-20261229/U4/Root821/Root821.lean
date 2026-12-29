import Table820
import Bound819
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

def box821 (a b c:ℕ) : Prop :=
  L a b≤215 ∧ a≤108 ∧ b≤169 ∧ c≤1256 ∧ band772 a b c ∧ deficit a b c+72<16*L a b

theorem bound821 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (band:band772 a b c) (bad:¬GridSpan a b c (expected a b c)) : box821 a b c := by
  have short:L a b<216:=by
    by_contra! g
    obtain ⟨s,hs,ht,miss⟩:=reduce819 st ha edge band bad g
    exact miss (Mini.checked820 hs ht)
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have eq:expected a b c+deficit a b c=a*b:=by
    have h:=band.2.1;unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun v=>c*v) eq]
  obtain ⟨aa,bb,cc⟩:=dimensions819 ha ab ll short eq price band.2.1
  exact ⟨by omega,aa,bb,cc,band,bound813 st ha edge band bad⟩

def final821 (P:Scope):Scope := fun a b c => final816 P a b c ∧ box821 a b c

theorem reduced821 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final821 P) := by
  refine (reduced816 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have band:=p.1.1.2.2.2.2.2.2.1
  exact bad (w st ⟨⟨p.1,bound821 st ha lo band bad⟩,p.2⟩ lo gap ha nh hard)

theorem official821 : RootPortFourth198 (fun a b c=>¬box821 a b c) := by
  apply (reduced821 _).mpr
  intro a b c _ p
  exact ((retains731 _ p.1.1.1.1.1.1.1.1) p.1.2).elim

theorem long821 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (high:8*L a b<deficit a b c) (long:216≤L a b) : GridSpan a b c (expected a b c) := by
  rcases le_or_gt (16*L a b) (deficit a b c+72) with g|g
  · exact high816 st ha edge g
  rcases le_or_gt (c+54) (2*L a b) with h|h
  · exact lower757 ha st.ordered₁ edge h
  by_contra bad
  have lim:=(bound821 st ha edge ⟨h,high,by omega⟩ bad).1
  omega
#print axioms reduced821
#print axioms long821
#print axioms official821
end RectangularH3.Upper.Ridge
