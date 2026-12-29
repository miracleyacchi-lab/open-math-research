import Clear787
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 150000
variable {a b c s : ℕ}

theorem high788 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:19*L a b≤deficit a b c+72) : GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  rcases le_or_gt (23*L a b) (deficit a b c+60) with g|g
  · exact through771 st ha edge g
  rcases le_or_gt (c+54) (2*L a b) with h|h
  · exact lower757 ha ab edge h
  by_contra bad
  have few:=small787 st ha edge ⟨h,by omega,g⟩ bad
  have many:=(Nat.le_div_iff_mul_le lp).mpr big
  omega

def test788 (a b c:ℕ):Prop :=
  let l:=L a b
  let e:=deficit a b c
  let s:=(e+72)/l
  e+72<19*l ∧ (106≤l → s*(s-1)≤l+10 ∧ (s*l+s≤e → s*(s+1)≤l+10))

theorem add788 (st:Strict a b c) (ha:48≤a) (lo:L a b+5≤c)
    (band:band772 a b c) (bad:¬GridSpan a b c (expected a b c)) : test788 a b c := by
  have n:=pin781 st ha lo band bad
  obtain ⟨cc,big,_⟩:=band
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  have small:deficit a b c+72<19*L a b:=lt_of_not_ge (fun h=>bad (high788 st ha lo h))
  refine ⟨small,fun h=>?_⟩
  have past:=left784 ha ab (by omega) big bad
  exact limit784 n.1 n.2.1 h (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)) past

def final788 (P:Scope):Scope:=fun a b c=>final782 P a b c ∧ test788 a b c

theorem reduced788 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final788 P) := by
  refine (reduced782 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have band:=(bounds782 ha st.ordered₁ p.1).2.1
  exact bad (w st ⟨⟨p.1,add788 st ha lo band bad⟩,p.2⟩ lo gap ha nh hard)
theorem official788 : RootPortFourth198 (fun a b c => ¬ test788 a b c) := by
  apply (reduced788 _).mpr
  intro a b c _ p
  exact ((retains731 _ p.1.1.1.1.1) p.1.2).elim
#print axioms high788
#print axioms reduced788
#print axioms official788
end RectangularH3.Upper.Ridge
