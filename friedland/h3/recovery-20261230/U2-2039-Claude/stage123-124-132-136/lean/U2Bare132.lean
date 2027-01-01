import U2Bare130
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}

/-- T translates all prefix differences. J covers the largest rounding loss. -/
def y132 (B G:Nat→Nat) (T J n:Nat):Nat:=T+sumV B n-(sumV G n+n*J)
def send132 (D B G:Nat→Nat) (T J i:Nat):Nat:=y132 B G T J (i+1)/D i

structure Flow132 (D B G lo hi:Nat→Nat) (a T J:Nat):Prop where
  pos:∀i,i<a→0<D i
  cap:∀i,i<a→D i≤J+1
  total:sumV G a+a*J≤sumV B a
  low:∀i,i<a→lo i*D i+(sumV G (i+1)+(i+1)*J)≤T+sumV B (i+1)
  high:∀i,i<a→T+sumV B (i+1)<(hi i+1)*D i+(sumV G (i+1)+(i+1)*J)

theorem room132 (ok:Flow132 D B G lo hi a T J) (lt:i<a):
    lo i≤send132 D B G T J i ∧ send132 D B G T J i≤hi i:=by
  have u:=ok.low i lt
  have v:=ok.high i lt
  unfold send132 y132
  constructor
  · exact (Nat.le_div_iff_mul_le (ok.pos i lt)).mpr (by omega)
  apply Nat.le_of_lt_succ
  rw [Nat.succ_eq_add_one]
  exact (Nat.div_lt_iff_lt_mul (ok.pos i lt)).mpr (by omega)

theorem round132 (ok:Flow132 D B G lo hi a T J) (lt:i<a):
    send132 D B G T J i*D i≤y132 B G T J (i+1) ∧
    y132 B G T J (i+1)≤send132 D B G T J i*D i+J:=by
  have md:=Nat.mod_lt (y132 B G T J (i+1)) (ok.pos i lt)
  have cap:=ok.cap i lt
  have eq:=Nat.div_add_mod (y132 B G T J (i+1)) (D i)
  rw [Nat.mul_comm] at eq
  unfold send132
  omega

theorem balance132 (ok:Flow132 D B G lo hi a T J) (lt:i<a):
    G i+send132 D B G T J i*D i≤B i+send132 D B G T J (prev a i)*D (prev a i):=by
  have old:prev a i<a:=by unfold prev;split <;>omega
  have less: y132 B G T J i≤send132 D B G T J (prev a i)*D (prev a i)+J:=by
    apply Nat.le_trans _ (round132 ok old).2
    by_cases h:i=0
    · have e:prev a i+1=a:=by simp [prev,h];omega
      rw [e,h]
      have total:=ok.total
      unfold y132
      simp only [sumV,Nat.zero_mul]
      omega
    rw [show prev a i+1=i by unfold prev;rw [if_neg h];omega]
    exact Nat.le_refl _
  have push:sumV G (i+1)+(i+1)*J≤T+sumV B (i+1):=
    Nat.le_trans (Nat.le_add_left _ _) (ok.low i lt)
  have le:=(round132 ok lt).1
  unfold y132 at le less
  rw [sumV,sumV,Nat.succ_mul i J] at le push
  omega

#print axioms balance132
end RectangularH3.U2Jan.Num120
