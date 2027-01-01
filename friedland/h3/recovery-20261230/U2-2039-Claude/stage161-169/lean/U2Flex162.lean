import U2Flex161
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

theorem flex162 (ha:0<a) (cap:a≤8) (hd:0<d)
    (bounds:∀i,i<a→d≤D i ∧ D i≤d+1) (osc:osc135 B G a X)
    (margin:H*(d+1)+4*X+8<(m-H+1)*d)
    (total:sumV G a+a*d≤sumV B a):
    ∃q:Nat→Nat,(∀i,i<a→H≤q i ∧ q i≤m-H) ∧
      ∀i,i<a→G i+q i*D i≤B i+q (prev a i)*D (prev a i):=by
  let j:=(sumV B a-sumV G a)/a
  have low:d≤j:=by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm];omega
  have mid:j*a≤sumV B a-sumV G a:=Nat.div_mul_le_self _ _
  have high:sumV B a-sumV G a<(j+1)*a:=(Nat.div_lt_iff_lt_mul ha).mp
    (show (sumV B a-sumV G a)/a<j+1 from Nat.lt_succ_self j)
  rw [Nat.mul_comm j] at mid
  rw [Nat.mul_comm (j+1)] at high
  let T:=H*(d+1)+2*X
  have pre (i:Nat) (hi:i<a):=
    tight161 (n:=i+1) ha cap hi osc
      (show sumV G a+a*j≤sumV B a by omega)
      (show sumV B a<sumV G a+a*(j+1) by omega)
  have f:Flow132 D B G (fun _=>H) (fun _=>m-H) a T j:=by
    refine ⟨fun i hi=>Nat.lt_of_lt_of_le hd (bounds i hi).1,fun i hi=>?_,by omega,?_,?_⟩
    · have t:=bounds i hi
      omega
    · intro i hi
      have v:=pre i hi
      have u:=Nat.mul_le_mul_left H (bounds i hi).2
      unfold T
      omega
    intro i hi
    have u:=Nat.mul_le_mul_left (m-H+1) (bounds i hi).1
    have v:=pre i hi
    unfold T
    omega
  exact ⟨_,fun _ h=>room132 f h,fun _ h=>balance132 f h⟩

theorem cover162 (hp:l≤p) (hl:d+4≤l):p*(d+1)≤(p-3)*l:=by
  have t:=Nat.mul_le_mul_left p hl
  rw [Nat.sub_mul]
  rw [show d+4=d+1+3 by omega,Nat.mul_add] at t
  omega

theorem price162 (gap:d+1≤l) (t:d+1≤x):x≤(x-d)*l:=by
  have w:=Nat.mul_le_mul_left (x-d) gap
  have v:=Nat.mul_le_mul_right d (show 1≤x-d by omega)
  rw [Nat.mul_add,Nat.mul_one] at w
  rw [Nat.one_mul] at v
  omega

#print axioms flex162
end RectangularH3.U2Jan.Num120
