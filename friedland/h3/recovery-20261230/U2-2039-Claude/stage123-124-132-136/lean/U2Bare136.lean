import U2Bare135
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}

def edge136 (m d:Nat):Nat:=m/2*d
theorem margin136 (ha:a≤8) (big:240≤d) (sz:16*(d+5)≤m)
    (low:d≤x) (high:x≤d+2):
    m/4*x+a*(6*m)≤edge136 m d ∧ edge136 m d+a*(6*m)<(m-m/4+1)*x:=by
  unfold edge136
  have over:=Nat.mul_le_mul_right (6*m) ha
  have u:=Nat.mul_le_mul_left (m/4) high
  rw [Nat.mul_add] at u
  have r0:=Nat.mul_le_mul_left (m-m/4+1) low
  have y:=Nat.mul_le_mul_left (m/2-m/4) big
  have z:=Nat.mul_le_mul_left (m-m/4+1-m/2) big
  have key:240*(m/2-m/4)≤m/2*d-m/4*d:=by
    rw [Nat.mul_comm 240,←Nat.sub_mul];exact y
  have key2:240*(m-m/4+1-m/2)≤(m-m/4+1)*d-m/2*d:=by
    rw [Nat.mul_comm 240,←Nat.sub_mul];exact z
  omega

theorem smooth136 (ha:0<a) (cap:a≤8) (big:240≤d) (sz:16*(d+5)≤m)
    (bounds:∀i,i<a→d≤D i ∧ D i≤d+2)
    (osc:osc135 B G a (6*m))
    (total:sumV G a+a*(d+1)≤sumV B a):
    ∃q:Nat→Nat,(∀i,i<a→m/4≤q i ∧ q i≤m-m/4) ∧
      ∀i,i<a→G i+q i*D i≤B i+q (prev a i)*D (prev a i):=by
  let j:=(sumV B a-sumV G a)/a
  have low:d+1≤j:=by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm]
    omega
  have mid:j*a≤sumV B a-sumV G a:=Nat.div_mul_le_self _ _
  have high:sumV B a-sumV G a<(j+1)*a:=(Nat.div_lt_iff_lt_mul ha).mp
    (show (sumV B a-sumV G a)/a<j+1 from Nat.lt_succ_self j)
  rw [Nat.mul_comm j] at mid
  rw [Nat.mul_comm (j+1)] at high
  have f:Flow132 D B G (fun _=>m/4) (fun _=>m-m/4) a (edge136 m d) j:=by
    refine flow135 ha osc ?_ ?_ (by omega) (by omega) ?_ ?_
    · intro i hi
      have t:=bounds i hi
      omega
    · intro i hi
      have t:=bounds i hi
      omega
    · intro i hi
      exact (margin136 cap big sz (bounds i hi).1 (bounds i hi).2).1
    intro i hi
    exact (margin136 cap big sz (bounds i hi).1 (bounds i hi).2).2
  exact ⟨_,fun _ h=>room132 f h,fun _ h=>balance132 f h⟩
#print axioms smooth136
end RectangularH3.U2Jan.Num120
