import U5Original25CacheLowDegreePhaseAndPhysicalFrameOnActual395Dec27
import SlimFifthDegree13ArithmeticDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.H3Split28
set_option maxHeartbeats 3000000

theorem at500 {a b t m D : ℕ} (ha : 13≤a) (au : a≤24) (w : 500≤b)
    (short : 100*t ≤ 37*b) (d : 14≤D) (dm : 2*m=b+D)
    (half : 2*D≤t) (est : 100*t < 246*(D+2)) : Fits a b t m D := by
  let T:=max (a+b-2+t-b-D) (2*m+2-b)
  let E:=m+2*(2*b+t+a)+2
  refine ⟨by omega,?_⟩
  change 4*D*T+E≤2*D*m
  have key : ∃ k:ℕ, k≤D ∧ 4*k*T+E≤2*k*m := by
    by_cases f : D≤36
    · exact ⟨14,d,by unfold T E;omega⟩
    by_cases s : D≤58
    · exact ⟨37,by omega,by unfold T E;omega⟩
    by_cases u : D≤69
    · exact ⟨59,by omega,by unfold T E;omega⟩
    exact ⟨70,by omega,by unfold T E;omega⟩
  obtain ⟨k,kd,p⟩:=key
  have pos : 0<k := by
    by_contra! n
    rw [show k=0 by omega] at p
    unfold E at p
    omega
  have lt : 2*T≤m := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have u : 4*k*T≤2*k*m := by omega
    nlinarith only [u]
  have z:=Nat.mul_le_mul_left (D-k) lt
  nlinarith only [p,z,congrArg (fun n:ℕ => n*m) (Nat.sub_add_cancel kd),
      congrArg (fun n:ℕ => n*T) (Nat.sub_add_cancel kd)]

theorem lower500 {a b c : ℕ} (ha : 13≤a) (au : a≤24) (w : 500≤b)
    (lo : L a b+5≤c) (hi : 3*b<deficit a b c) (sh : 100*(c-L a b)≤37*b)
    (dd : 14≤2*(expected a b c/a)-b) : GridSpan a b c (expected a b c) := by
  let t:=c-L a b
  let m:=expected a b c/a
  let D:=2*m-b
  let N:=a+b-2+c
  change 14≤D at dd
  change 100*t≤37*b at sh
  have hc:a+b-2+t=c:=by unfold t L;unfold L at lo;omega
  have dm:2*m=b+D:=by unfold D at *;omega
  have ht:2*D≤t:=by
    have p := original_rank_two_degree_le_offset79 a b t (by omega) (by omega)
    dsimp only at p
    rwa [hc] at p
  have est:100*t<246*(D+2):=by
    have h:= (V24Central.degree13 ha (by omega) hc rfl (show expected a b c/a=m from rfl)).1
    change b*t+b*N<(2*m+2)*N at h
    rw [dm,add_assoc,add_mul b] at h
    have bn : 100*N≤246*b:=by unfold N;omega
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    nlinarith only [h,Nat.mul_le_mul_left (D+2) bn]
  exact grid ⟨ha,by omega,by omega,lo,by omega,by omega,at500 ha au w sh dd dm ht est⟩ hi

#print axioms lower500
end RectangularH3.H3Split28
