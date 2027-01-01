import U2G149
import U2G150
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}
theorem prodval (u:Fin m) (v:Fin n):
    (finProdFinEquiv (u,v)).val=u.val*n+v.val:=by
  rw [finProdFinEquiv_apply_val,Nat.add_comm,Nat.mul_comm n]
theorem prodlt (u:Fin m) (v:Fin n):u.val*n+v.val<m*n:=by
  rw [←prodval]
  exact Fin.isLt _
theorem relay (hi:i<m) (hj:j<w) (hp:q<w) (p:Nat):
    bit (rc w (flags m w (z >>> p)*2^q) i j)=
      if q=j then bit (rc w z i p) else 0:=by
  rw [flags_read hi hj (Nat.pow_lt_pow_right (by decide) hp),
    Nat.testBit_shiftRight,Nat.add_comm p (i*w),Nat.testBit_two_pow]
  by_cases e:q=j <;>simp [e,rc]

theorem sumrc (f:Nat→Nat) (n i j w:Nat):
    bit (rc w (xx f n) i j)=∑l:Fin n,bit (rc w (f l.val) i j):=
  sumXX149 f n _

namespace Raw
variable {D:Raw}

structure OK (D:Raw):Prop where
  hk:0<D.k
  hn:0<D.n
  hw:D.n≤D.W
  hh:0<D.height
  bd:D.bounds=true
  red:D.reduced=true
  gl:solve (D.k*D.n) D.W D.whole D.last D.W=0

theorem checked (ok:D.check=true):D.OK:=by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hk,hn,hw,hh⟩,bd⟩,red⟩,gl⟩:=ok
  exact ⟨hk,hn,hw,hh,bd,red,gl⟩

def sel (o:D.OK) (s:Fin D.T) (l:Fin D.d):Fin D.n:=
  ⟨D.addr s.val l.val,Nat.mod_lt _ o.hn⟩

theorem rest_entry (o:D.OK) (s:Fin D.T) (i j:Fin D.n):
    bit (rc D.n (D.R s.val) i.val j.val)=
      ∑l:Fin D.d,if sel o s l=j then bit (rc D.n (D.R s.val) i.val (sel o s l).val) else 0:=by
  have eq:D.restore s.val=D.R s.val:=of_decide_eq_true (every_in o.red s.isLt)
  conv => lhs; rw [←eq,restore,sumrc]
  refine Finset.sum_congr rfl (fun l _=>?_)
  have hp:D.addr s.val l.val<D.n:=(sel o s l).isLt
  rw [relay i.isLt j.isLt hp]
  change (if (sel o s l).val=j.val then _ else _) = _
  by_cases e:sel o s l=j
  · rw [if_pos (congrArg Fin.val e),if_pos e]; rfl
  rw [if_neg (fun h=>e (Fin.ext h)),if_neg e]

theorem expand151 (o:D.OK) (s:Fin D.T) (f:Fin D.n→F)
    (hn:∀j,j<D.height→dot f (D.A s.val) j=0) (i:Fin D.n):
    f i=∑l:Fin D.d, bit (rc D.n (D.R s.val) i.val (sel o s l).val)*f (sel o s l):=by
  have eq:dot f (D.R s.val) i.val=f i:=solved149 f o.hh hn _ _ i
  conv => lhs; rw [←eq,dot]
  rw [Finset.sum_congr rfl (fun j _=>congrArg (· * f j) (rest_entry o s i j))]
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

#print axioms expand151
end Raw
end RectangularH3.U2Jan.Binary
