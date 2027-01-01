import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
variable {K N A L g p m h t z δ v C:ℕ}

/-- The worst loss from the twenty shared cells is at most 50m;
    when p ≤ 2L−4, it is at most 40m. -/
theorem loss65 (th:t+h=20) (vl:v≤4) (price:100≤2*C+5*v)
    (dm:δ≤5*m) (dh:δ≤2*h) :
    δ*(2*m+t)≤δ*v+2*C*m:=by
  have hh:=Nat.mul_le_mul_right (2*m) dh
  by_cases tv:t≤v
  · nlinarith only [hh,Nat.mul_le_mul_left δ tv,
      Nat.mul_le_mul_right m (show 2*h≤C by omega)]
  have q':δ*t+5*m*v≤δ*v+5*m*t:=by
    nlinarith only [congrArg (fun x=>δ*x) (Nat.sub_add_cancel (show v≤t by omega)),
      congrArg (fun x=>5*m*x) (Nat.sub_add_cancel (show v≤t by omega)),
      Nat.mul_le_mul_right (t-v) dm]
  nlinarith only [hh,q',Nat.mul_le_mul_right m (show 4*h+5*t≤2*C+5*v by omega)]

theorem gain65 (nk:K+A=5*N) (va:v≤4) (big:20≤L) (price:100≤2*C+5*v)
    (safety:N*C+A*v≤A*L) (pc:p+v≤2*L) (pg:p+m=g+L)
    (th:t+h=20) (tp:t≤p) (dz:5*m≤z+2*h) :
    K*m*g≤N*(h*(p-t)+z*g):=by
  let δ:=5*m-z
  have dm:δ≤5*m:=by unfold δ;omega
  have dh:δ≤2*h:=by unfold δ;omega
  have fill:5*m≤z+δ:=by unfold δ;omega
  suffices ok:N*δ*g≤A*m*g+N*h*(p-t) by
    nlinarith only [ok, Nat.mul_le_mul_right (N*g) fill,congrArg (fun x=>x*m*g) nk]
  by_cases cheap:N*δ≤A*m
  · exact (Nat.mul_le_mul_right g cheap).trans (Nat.le_add_right _ _)
  have cut:m+t≤L:=by
    by_contra! large
    have fee:40*N≤A*L:=by nlinarith only [safety,Nat.mul_le_mul_left N (show 40≤C by omega),Nat.zero_le (A*v)]
    have u:h*L≤20*m:=by
      nlinarith only [Nat.mul_le_mul_left t big,congrArg (fun x=>x*L) th,
        Nat.mul_le_mul_left 20 (show L≤m+t by omega)]
    have bad:N*δ≤A*m:=by
      apply Nat.le_of_mul_le_mul_right _ (show 0<L by omega)
      nlinarith only [Nat.mul_le_mul_left (N*L) dh,Nat.mul_le_mul_left (2*N) u,
        Nat.mul_le_mul_right m fee]
    exact cheap bad
  by_cases small:N*δ≤A*m+N*h
  · nlinarith only [Nat.mul_le_mul_right g small,Nat.mul_le_mul_left (N*h) (show g≤p-t by omega)]
  have mul:(A*m+N*h)*(L+m)+N*δ*(g+v)≤(A*m+N*h)*(g+v)+N*δ*(L+m):=by
    let q:=L+m-(g+v)
    have r:g+v+q=L+m:=by unfold q;omega
    nlinarith only [Nat.mul_le_mul_right q (show A*m+N*h≤N*δ by omega),
      congrArg (fun x=>(A*m+N*h)*x) r,congrArg (fun x=>N*δ*x) r]
  have bound:δ*(L+m)+h*v+h*t≤δ*v+h*(2*L)+C*m:=by
    have q:=Nat.mul_le_mul_right (2*L-v-t) dh
    have r:2*L-v-t+v+t=2*L:=by omega
    nlinarith only [q,congrArg (fun x=>δ*x) r,congrArg (fun x=>h*x) r,
      loss65 th va price dm dh]
  nlinarith only [mul,Nat.mul_le_mul_left N bound,Nat.mul_le_mul_right m safety,
    congrArg (fun x=>N*h*x) pg,congrArg (fun x=>N*h*x) (Nat.sub_add_cancel tp),Nat.zero_le (A*m*m)]

#print axioms loss65
#print axioms gain65
end RectangularH3.U2Jan
