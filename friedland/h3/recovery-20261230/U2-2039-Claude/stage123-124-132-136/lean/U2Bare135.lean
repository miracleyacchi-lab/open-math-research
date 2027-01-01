import U2Bare132
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}
variable {X:Nat}

def osc135 (B G:Nat→Nat) (a X:Nat):Prop:=
  ∀i,i<a→∀j,j<a→B i+G j≤B j+G i+X

theorem mean135 (ha:0<a) (osc:osc135 B G a X)
    (floor:sumV G a+a*J≤sumV B a)
    (ceil:sumV B a<sumV G a+a*(J+1)) (hi:i<a):
    B i≤G i+J+X ∧ G i+J≤B i+X:=by
  have high:=mono126 (n:=a) (u:=fun j=>B i+G j) (v:=fun j=>B j+G i+X)
    (fun j hj=>osc i hi j hj)
  have low:=mono126 (n:=a) (u:=fun j=>B j+G i) (v:=fun j=>B i+G j+X)
    (fun j hj=>osc j hj i hi)
  rw [split126,split126,split126,const126,const126,const126] at high low
  rw [Nat.mul_add,Nat.mul_one] at ceil
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_add]
    omega
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem prefix135 (ha:0<a) (osc:osc135 B G a X)
    (floor:sumV G a+a*J≤sumV B a)
    (ceil:sumV B a<sumV G a+a*(J+1)) (hn:n≤a):
    sumV B n≤sumV G n+n*J+a*X ∧ sumV G n+n*J≤sumV B n+a*X:=by
  have up:=mono126 (n:=n) (u:=B) (v:=fun i=>G i+J+X)
    (fun i hi=>(mean135 ha osc floor ceil (Nat.lt_of_lt_of_le hi hn)).1)
  have dn:=mono126 (n:=n) (u:=fun i=>G i+J) (v:=fun i=>B i+X)
    (fun i hi=>(mean135 ha osc floor ceil (Nat.lt_of_lt_of_le hi hn)).2)
  rw [split126,split126,const126,const126] at up dn
  have le:=Nat.mul_le_mul_right X hn
  omega

theorem flow135 (ha:0<a) (osc:osc135 B G a X)
    (pos:∀i,i<a→0<D i) (cap:∀i,i<a→D i≤J+1)
    (floor:sumV G a+a*J≤sumV B a)
    (ceil:sumV B a<sumV G a+a*(J+1))
    (lt:∀i,i<a→lo i*D i+a*X≤T)
    (ht:∀i,i<a→T+a*X<(hi i+1)*D i):Flow132 D B G lo hi a T J:=by
  refine ⟨pos,cap,floor,?_,?_⟩
  · intro i hi
    have j:=lt i hi
    have v:=prefix135 (n:=i+1) ha osc floor ceil hi
    omega
  intro i hx
  have j:=ht i hx
  have v:=prefix135 (n:=i+1) ha osc floor ceil hx
  omega

#print axioms flow135
end RectangularH3.U2Jan.Num120
