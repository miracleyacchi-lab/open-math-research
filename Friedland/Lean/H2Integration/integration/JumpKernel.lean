

/-! Exact indexing into the archived seed stream.  The reduction uses
two affine coefficients per binary digit. It also applies to the
coordinate multipliers, whose seed is 173. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
namespace Jump
set_option maxHeartbeats 2400000
abbrev m : Nat:=2^32
abbrev Aff:=Nat × Nat
def step : Aff:=(1664525,1013904223)
def act (f:Aff) (x:Nat) := (f.1*x+f.2)%m
def compose (f g:Aff) : Aff:=((f.1*g.1)%m,(f.1*g.2+f.2)%m)

theorem compose_act (f g:Aff) (x:Nat) :
    act (compose f g) x=act f (act g x) := by
  simp only [act,compose,Nat.add_mod_mod]
  rw [← Nat.mod_add_mod, Nat.mod_mul_mod,Nat.mod_add_mod]
  symm
  rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]

def jump : Nat→Nat→Aff
  | 0,_ => (1,0)
  | k+1,n => let f:=jump k (n/2)
             let t:=compose f f
             if n%2=0 then t else compose step t

variable (lcg:Nat→Nat→Nat) (start:∀ seed,lcg seed 0=seed)
  (stepEq:∀ seed i,lcg seed (i+1)=(1664525*lcg seed i+1013904223)%m)

include stepEq in
theorem correct (k n:Nat) (h:n<2^k) (seed i:Nat) :
    act (jump k n) (lcg seed i)=lcg seed (i+n)%m := by
  induction k generalizing i n with
  | zero =>
    have he:n=0:=by rw [Nat.pow_zero] at h;omega
    simp [he,jump,act]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have half:n/2<2^k:=by omega
    have square:act (compose (jump k (n/2)) (jump k (n/2))) (lcg seed i)=
        lcg seed (i+n/2+n/2)%m:=by
      rw [compose_act,ih _ half]
      have he (f:Aff) (x:Nat):act f (x%m)=act f x:=by
        unfold act
        rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
      rw [he,ih _ half]
    rw [jump]
    split
    · rw [square,show i+n/2+n/2=i+n by omega]
    · rw [compose_act,square,show i+n=i+n/2+n/2+1 by omega,stepEq seed (i+n/2+n/2)]
      rw [Nat.mod_mod]
      unfold act step
      rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]

def fast (seed i:Nat) := (act (jump 20 (i+1)) seed / 256)%1009

include start stepEq in
theorem draw_eq (seed i:Nat) (hi:i+1<2^20) : (lcg seed (i+1)/256)%1009=fast seed i:= by
  have h:=correct lcg stepEq 20 (i+1) hi seed 0
  rw [Nat.zero_add,start] at h
  have hv:lcg seed (i+1)%m=lcg seed (i+1):=by rw [stepEq,Nat.mod_mod]
  rw [hv] at h
  rw [fast,h]

#print axioms draw_eq
end Jump
end ResearchVerification.Friedland.SquareH2.PivotWitness
