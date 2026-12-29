import Caps799
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

def box800 (a b c : ℕ) : Prop :=
  (deficit a b c+72<18*L a b) ∧ a≤141 ∧ b≤316 ∧ L a b≤363 ∧ c≤1824 ∧
    band772 a b c ∧ narrow781 a b c ∧ test788 a b c ∧ region798 a b c

theorem bound800 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (band:band772 a b c) (bad:¬GridSpan a b c (expected a b c)) : box800 a b c := by
  have n:=pin781 st ha edge band bad
  have t:=add788 st ha edge band bad
  have area:=region_of_bad798 st ha edge band bad
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  have miss:=n.2.2.2.2.2
  obtain ⟨top,aa,bb,cap,f,g⟩:=dimensions799 ha ab ll n.1 area.1 miss area.2
  have eq:expected a b c+deficit a b c=a*b:=by
    have h:=band.2.1;unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun v=>c*v) eq]
  exact ⟨(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_of_le top),aa,bb,cap,
    span799 ha ab ll cap band.2.1 (Nat.div_mul_le_self _ _) eq price f g,band,n,t,area⟩

def final800 (P:Scope):Scope:=fun a b c=>final788 P a b c ∧ box800 a b c

theorem reduced800 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final800 P) := by
  refine (reduced788 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have band:=(bounds782 ha st.ordered₁ p.1.1).2.1
  exact bad (w st ⟨⟨p.1,bound800 st ha lo band bad⟩,p.2⟩ lo gap ha nh hard)

theorem official800 : RootPortFourth198 (fun a b c=>¬box800 a b c) := by
  apply (reduced800 _).mpr
  intro a b c _ p
  exact ((retains731 _ p.1.1.1.1.1.1) p.1.2).elim

theorem high800 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:18*L a b≤deficit a b c+72) : GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  rcases le_or_gt (23*L a b) (deficit a b c+60) with g|g
  · exact through771 st ha edge g
  rcases le_or_gt (c+54) (2*L a b) with h|h
  · exact lower757 ha ab edge h
  by_contra bad
  exact not_lt.mpr big (bound800 st ha edge ⟨h,by omega,g⟩ bad).1
#print axioms high800
#print axioms bound800
#print axioms official800
#print axioms reduced800
end RectangularH3.Upper.Ridge
