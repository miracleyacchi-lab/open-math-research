import U2Subset122
import U2Stage119
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}
namespace Num120
variable {u:Plan}

def make123 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b))
    (g:Fin a) (ok:valid a b c r u g.val=true):
    Quota116 (@prev59 a) next59 (shared59 b r) (spare59 b r) (K63 b r g) (ell63 c r g) g:=by
  have ht:=unpack122 ok
  have bounds:=ht.1
  simp only [valid122] at bounds
  have ig:=bounds.2.2.1
  have jg:=bounds.2.2.2.1
  have ij:=bounds.2.2.2.2.1
  have ni:=bounds.2.2.2.2.2.1
  have nj:=bounds.2.2.2.2.2.2.1
  have pi:=bounds.2.2.2.2.2.2.2.1
  have qj:=bounds.2.2.2.2.2.2.2.2.1
  have fi:=bounds.2.2.2.2.2.2.2.2.2.1
  have fj:=bounds.2.2.2.2.2.2.2.2.2.2.1
  have hp:=bounds.2.2.2.2.2.2.2.2.2.2.2.1
  have hq:=bounds.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl:=bounds.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ai:active u g.val (u.i g.val)=u.P g.val:=by simp [active]
  have aj:active u g.val (u.j g.val)=u.Q g.val:=by simp [active,Ne.symm ij]
  refine ⟨left122 g ok,right122 g ok,u.P g.val,u.Q g.val,
    fun t=>M a r u g.val t.val,fun t=>F a b r u g.val t.val,
    fun h=>ig (congrArg Fin.val h),fun h=>jg (congrArg Fin.val h),fun h=>ij (congrArg Fin.val h),
    fun h=>ni (congrArg Fin.val h),fun h=>nj (congrArg Fin.val h),?_,?_,?_,?_,?_,?_,?_,
    capacityF122 a b r _ _ _ u ai fi,capacityF122 a b r _ _ _ u aj fj,
    hp,hq,hl,subset122 _ _ ht.2⟩
  · simp [M]
  · change M a r u g.val (prev a g.val)=0
    simp [M]
  · simp [F]
  · intro t
    rw [size115,(sizes59 ha lo up t).1]
    change M a r u g.val t.val≤count a r t.val
    unfold M
    split <;>omega
  · rw [size115,(sizes59 ha lo up _).1]
    exact capacity122 a r _ _ _ u ai pi
  · rw [size115,(sizes59 ha lo up _).1]
    exact capacity122 a r _ _ _ u aj qj
  intro t
  change F a b r u g.val t.val≤spare a b r t.val
  unfold F
  split <;>omega

theorem verify123 (ok:pass a b c r u=true):GridSpan a b c r:=by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ha,hc,lo,up,ac⟩,good⟩,pay⟩:=ok
  let schedule:Numerics119 a b c r:=
    fun g=>make123 ha lo up g (all121 good g.isLt)
  refine grid119 ha hc lo up ac ⟨schedule,?_⟩
  intro i
  have hl:=all121 pay i.isLt
  rw [load,decide_eq_true_eq,sum121,sum121] at hl
  rw [size115,(sizes59 ha lo up i).1]
  refine le_trans (b:=((∑ g:Fin a, if u.i g.val=i.val then u.P g.val else 0) +
    ∑ g:Fin a, if u.j g.val=i.val then u.Q g.val else 0)) ?_ hl
  apply le_of_eq
  congr 1
  · refine Finset.sum_congr rfl fun g _=>?_
    by_cases hi:(schedule g).i=i
    · rw [if_pos hi,if_pos (show u.i g.val=i.val from congrArg Fin.val hi)]
      rfl
    · rw [if_neg hi,if_neg (show u.i g.val≠i.val from fun z=>hi (Fin.ext z))]
  · refine Finset.sum_congr rfl fun g _=>?_
    by_cases hj:(schedule g).j=i
    · rw [if_pos hj,if_pos (show u.j g.val=i.val from congrArg Fin.val hj)]
      rfl
    · rw [if_neg hj,if_neg (show u.j g.val≠i.val from fun z=>hj (Fin.ext z))]

theorem checkedTrial123:GridSpan 5 16 25 46:=verify123 trial_ok

#print axioms make123
#print axioms verify123
#print axioms checkedTrial123
end Num120
end
end RectangularH3.U2Jan
