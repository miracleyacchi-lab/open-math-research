import MultiPhysical
import FABRoot
namespace RectangularH3.HalfBox
open Backwards107 Backwards107.YearEnd Reduction980
set_option Elab.async false
set_option maxHeartbeats 5500000
variable {a b r:ℕ}

/-- The two deficit bounds alone provide enough planes even when the
    order of the two axes is reversed. -/
theorem large_axis (ha:6≤a) (even:a%2=0) (div:a∣2*r)
    (area:a*b<2*r) (lo:3*b<a*b-r) (lo':3*a<a*b-r) :
    MultiPlane.axis a b r=true := by
  let s:=a/2
  have hs:3≤s := by unfold s;omega
  have aa:a=2*s := by unfold s;omega
  obtain ⟨m,eq⟩:=div
  have rr:r=s*m := by rw [aa,Nat.mul_assoc] at eq;omega
  have bm:b<m := Nat.lt_of_mul_lt_mul_left (area.trans_eq eq)
  let E:=a*b-r
  have ek:E=s*(2*b-m) := by
    unfold E
    rw [rr,aa,Nat.mul_sub,show 2*s*b=s*(2*b) by ring]
  have big:6<2*b-m := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    rw [←ek]
    unfold E
    omega
  let K:=2*b-m-2
  have pos:0<K := by unfold K;omega
  have e:E=s*(K+2) := by rw [ek,show K+2=2*b-m by unfold K;omega]
  have small:3*(K+2)≤E := e.symm ▸ Nat.mul_le_mul_right _ hs
  have kk:E=(s-2)*K+2*K+s*2 := by
    rw [e,Nat.mul_add,Nat.sub_mul]
    have := Nat.mul_le_mul_right K (show 2≤s by omega)
    omega
  have gap:m-b<(s-2)*K := by
    change 3*b<E at lo
    change 3*a<E at lo'
    have k:K=2*b-m-2:=rfl
    omega
  have divq:(m-b)/K<s-2:=(Nat.div_lt_iff_lt_mul pos).mpr gap
  have ms:r/s=m := by rw [rr,Nat.mul_div_cancel_left _ (by omega)]
  unfold MultiPlane.axis
  dsimp only
  change decide (a=2*s ∧ r=s*(r/s) ∧ b<r/s ∧ r/s+2<2*b ∧
    (r/s-b)/(2*b-r/s-2)+3≤s)=true
  apply decide_eq_true
  rw [ms]
  exact ⟨aa,rr,bm,by omega,show (m-b)/K+3≤s by omega⟩

theorem large_grid (w:literalFiniteWindow0031 a b r) (q:Q193 a b r)
    (h:Half a b r) : GridSpan a b (smallRankHigh0225 a b r) r := by
  have ha:13≤a := by rcases w.2.2.2.2.2.1 with u|u|u <;> omega
  have ab:=w.2.1
  have lo:=w.2.2.2.2.2.2.2
  have area:=area1118 w
  have nf:=not_full w q
  have H : MultiPlane.check a b (smallRankHigh0225 a b r)=true := by
    unfold MultiPlane.check
    rw [top w]
    apply Bool.or_eq_true_iff.mpr
    rcases h with d|d
    · exact .inl (large_axis (by omega) (even_of_half d nf.1) d area lo (by omega))
    · right
      apply large_axis (by omega) (even_of_half d nf.2) d <;> rw [Nat.mul_comm b a] <;> omega
  have H':=MultiPlane.sound H
  rwa [top w] at H'

theorem every_half : Box193 Half := by
  intro a b r h w q _ _ _ _
  exact large_grid w q h

theorem remove_half (S:Scope) : Box193 S ↔ Box193 (other S) := by
  refine ⟨fun g a b r h => g a b r h.1,?_⟩
  intro g a b r h w q d t u v
  by_cases z : Half a b r
  · exact large_grid w q z
  exact g a b r ⟨h,z⟩ w q d t u v

theorem both_reduced : finite1275 ↔ Box193 (other A) ∧ Box193 (other B) :=
  and_congr (remove_half A) (remove_half B)

#print axioms large_axis
#print axioms large_grid
#print axioms every_half
#print axioms remove_half
#print axioms both_reduced
end RectangularH3.HalfBox
