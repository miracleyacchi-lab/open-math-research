import Cover806
import Switch807
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 155000
variable {a b c l e j r x y : ℕ}

theorem anti809 {u v d : ℕ} (lo:0<u) (uv:u≤v) : (d-v)*l/v≤(d-u)*l/u := by
  apply (Nat.le_div_iff_mul_le lo).mpr
  exact (Nat.mul_le_mul_left _ uv).trans ((Nat.div_mul_le_self _ _).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left uv d)))

structure Table809 (a b c l e j:ℕ) : Prop where
  ha:48≤a
  ab:a≤b
  edge:L a b+5≤c
  big:8*l<e
  index:11≤j
  strict:3*(j-2)<a
  ll:L a b=l
  ee:deficit a b c=e
  top:c=expected a b c*l/e
  rich:e+(j+2)≤expected a b c
  price:c*e≤expected a b c*l

theorem last809 (T:Table809 a b c l e j) (lo:x≤e) (hi:e≤y)
    (fit:Windows.funded a b e (j-1)) (ok:last807 a b l (j-1) x y=true) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨ha,ab,edge,big,hj,ka,ll,ee,top,room,price⟩:=T
  simp only [last807,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨xp,mass,cap,fund,major,minor⟩,scan⟩:=ok
  have v:l+2=a+b:=by unfold L at ll;omega
  have eq:a*b-e=expected a b c:=by unfold deficit at ee;omega
  have C:=anti809 (l:=l) (d:=a*b) xp lo
  have D:=anti809 (l:=l) (d:=a*b) (by omega:0<e) hi
  rw [eq,←top] at C D
  have pay:pay700 l e c (j-1):=by
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · exact (Nat.mul_le_mul hi hi).trans (fund.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right lo l)))
    · exact major.trans (Nat.mul_le_mul (Nat.sub_le_sub_left hi _) (Nat.sub_le_sub_right D _))
    · exact minor.trans (Nat.mul_le_mul (Nat.sub_le_sub_right lo _) (Nat.sub_le_sub_right D _))
  have R:a*b-y≤expected a b c:=by omega
  subst l e
  exact interval806 C R hi (by omega) (by omega) (by omega) price edge (by omega)
    (by omega) (by omega) (by omega) (by omega) fit pay scan
#print axioms anti809
#print axioms last809
end RectangularH3.Upper.Ridge.Fine
