import U2Bare141
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

theorem edge161 (hn:n≤a) (hB:∀j,n≤j→j<a→x+G j≤W+B j):
    (a-n)*x+sumV G a+sumV B n≤(a-n)*W+sumV B a+sumV G n:=by
  induction a with
  | zero=>have e:n=0:=by omega
          simp [e,Nat.add_comm]
  | succ a ih=>
    by_cases eq:n=a+1
    · simp [eq,Nat.add_comm]
    have ha:n≤a:=by omega
    have z:=hB a ha (Nat.lt_succ_self a)
    have e:=ih ha (fun j p t=>hB j p (by omega))
    rw [show a+1-n=a-n+1 by omega,Nat.succ_mul,Nat.succ_mul,
      sumV,sumV]
    omega

theorem cross161 (hn:n≤a) (osc:osc135 B G a X):
    a*sumV B n+n*sumV G a ≤ a*sumV G n+n*sumV B a+n*(a-n)*X:=by
  have h (j:Nat) (hj:n≤j) (ju:j<a):
      sumV B n+n*G j≤sumV G n+n*B j+n*X:=by
    have v:=mono126 (n:=n) (u:=fun i=>B i+G j) (v:=fun i=>G i+B j+X)
      (fun i hi=>by have z:=osc i (by omega) j ju;omega)
    rw [split126,split126,split126,const126,const126,const126] at v
    exact v
  have v:=edge161 (x:=sumV B n) (W:=sumV G n+n*X)
    (G:=fun j=>n*G j) (B:=fun j=>n*B j) hn (fun j p t=>by have z:=h j p t;omega)
  have mult (u:Nat→Nat) (a:Nat):sumV (fun j=>n*u j) a=n*sumV u a:=by
    induction a with
    | zero=>simp [sumV]
    | succ a ih=>rw [sumV,sumV,ih,Nat.mul_add]
  rw [mult,mult,mult,mult,Nat.mul_add,←Nat.mul_assoc (a-n) n X,Nat.mul_comm (a-n) n] at v
  have f (w:Nat): (a-n)*w+n*w=a*w:=by rw [←Nat.add_mul,Nat.sub_add_cancel hn]
  have z:=f (sumV B n)
  have z':=f (sumV G n)
  omega

theorem range161 (ha:0<a) (cap:a≤8) (hn:n≤a):
    n*(a-n)≤a*2:=by
  have l:n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8:=by omega
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem tight161 (ha:0<a) (cap:a≤8) (hn:n≤a) (osc:osc135 B G a X)
    (floor:sumV G a+a*J≤sumV B a)
    (ceil:sumV B a<sumV G a+a*(J+1)):
    sumV B n≤sumV G n+n*J+(2*X+8) ∧ sumV G n+n*J≤sumV B n+2*X:=by
  have z:=cross161 hn osc
  have z':=cross161 hn (B:=G) (G:=B) (X:=X)
    (fun i hi j hj=>by have w:=osc j hj i hi;omega)
  have pos:=Nat.mul_le_mul_left n floor
  have neg:=Nat.mul_le_mul_left n (Nat.le_of_lt ceil)
  rw [Nat.mul_add,Nat.mul_left_comm n a J] at pos
  rw [Nat.mul_add,Nat.mul_left_comm n a,Nat.mul_add,Nat.mul_one,Nat.mul_add a (n*J)] at neg
  have edge:=Nat.mul_le_mul_right X (range161 ha cap hn)
  rw [Nat.mul_assoc a 2 X] at edge
  have small:=Nat.mul_le_mul_left a (show n≤8 by omega)
  constructor <;>apply Nat.le_of_mul_le_mul_left _ ha <;>simp only [Nat.mul_add] <;>omega

#print axioms tight161
end RectangularH3.U2Jan.Num120
