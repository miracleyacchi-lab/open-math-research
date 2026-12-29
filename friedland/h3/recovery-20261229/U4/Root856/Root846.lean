import Root838
import Thirteen843
import Book845
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 150000
variable {a b c s : ℕ}

theorem bound846 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (band:band772 a b c) (bad:¬GridSpan a b c (expected a b c)) :
    deficit a b c+72<13*L a b := by
  have n:=(bound800 st ha edge band bad).2.2.2.2.2.2.1
  obtain ⟨lt,aa,bb,_,_,_⟩:=bound821 st ha edge band bad
  have cc:=band.1
  have big:=band.2.1
  let s:=(deficit a b c+72)/L a b
  change 8≤s ∧ s≤21 ∧ b<cut s ∧ 3*s<a ∧ 3*s*(a-20)≤(a-3*s)*b+216 ∧ s*s≤L a b+3*s+12 at n
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  by_contra! many
  have hs:13≤s:=(Nat.le_div_iff_mul_le lp).mpr many
  have bound:=bound838 st ha edge band bad
  have ht:s<14:=(Nat.div_lt_iff_lt_mul lp).mpr bound
  have low:s*L a b≤deficit a b c+72:=Nat.div_mul_le_self _ _
  have high:deficit a b c+72<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  obtain ⟨le,eq⟩:=top709 (c:=c) ha ab (by omega) (by omega)
  let x:=expected a b c*L a b/deficit a b c
  have ex : deficit a b x=deficit a b c:=by unfold deficit;rw [eq]
  have xtop : x=expected a b x*L a b/deficit a b x:=by rw [eq,ex]
  change c≤x at le
  obtain ⟨_,_,_,_,v,z⟩:=n
  rw [show s=13 by omega] at v z
  have ok:=thirteen843 (c:=x) Mini.Next.full845 ha ab (by omega) aa bb lt v z (by omega)
    (by rw [ex];omega) (by rw [ex];omega) (by rw [ex];omega) xtop
  exact bad (grid_on_smaller_critical_plateau le eq.symm (complex_of_grid ok))
#print axioms bound846
def final846 (P:Scope):Scope :=
  fun a b c => final838 P a b c ∧ deficit a b c+72<13*L a b

theorem reduced846 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final846 P) := by
  refine (reduced838 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have band:=p.1.1.1.2.2.2.2.2.1
  exact bad (w st ⟨⟨p.1,bound846 st ha lo band bad⟩,p.2⟩ lo gap ha nh hard)

theorem high846 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:13*L a b≤deficit a b c+72) : GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  rcases le_or_gt (23*L a b) (deficit a b c+60) with g|g
  · exact through771 st ha edge g
  rcases le_or_gt (c+54) (2*L a b) with h|h
  · exact lower757 ha ab edge h
  by_contra bad
  exact not_lt.mpr big (bound846 st ha edge ⟨h,by omega,g⟩ bad)
theorem official846 : RootPortFourth198 (fun a b c=>13*L a b≤deficit a b c+72) := by
  intro a b c st p lo _ ha
  exact fun _ _ => high846 st ha lo p.1
#print axioms reduced846
#print axioms high846
#print axioms official846
end RectangularH3.Upper.Ridge
