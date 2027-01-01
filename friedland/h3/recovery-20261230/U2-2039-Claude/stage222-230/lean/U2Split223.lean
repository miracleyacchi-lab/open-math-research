import U2Split222
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}

def A (i:Fin a):Fin a:=next59 (next59 i)
def B (i:Fin a):Fin a:=next59 (A i)
def sel (a:ℕ):Fin 3:=if a=5 then 1 else 0
def send (i:Fin a) (t:Fin 3):Fin a:=if t=1 then B i else A i

def route223 (a:ℕ):Prop:=∀i:Fin a,
  A i≠i ∧ A i≠next59 i ∧ B i≠i ∧ B i≠next59 i ∧ B i≠A i ∧
  next59 (A i)≠i ∧ next59 (B i)≠i ∧ next59 (next59 i)≠i ∧
  send (next59 i) 1≠i ∧ send (next59 i) 1≠A i ∧ send (next59 i) 1≠B i ∧
  send (A i) 0≠i ∧ send (A i) 0≠A i ∧ send (A i) 0≠B i ∧
  send (B i) (sel a)≠i ∧ send (B i) (sel a)≠A i ∧ send (B i) (sel a)≠B i

instance (a:ℕ):Decidable (route223 a):=by unfold route223;infer_instance
theorem routes (lo:5≤a) (hi:a≤8):route223 a:=by
  have h:a=5 ∨ a=6 ∨ a=7 ∨ a=8:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

structure Plan (a:ℕ) where
  lo:5≤a
  hi:a≤8
  D:ℕ
  n:Fin a→Fin 3→ℕ
  h:Fin a→ℕ
  v:Fin a→ℕ
  one:∀i,n i 2=1
  plenty:∀i t,t≠2→3*D≤n i t
  first:∀i,v i≤h i
  last:∀i,h i≤D

namespace Plan
variable (u:Plan a)
abbrev Point:=Σ i:Fin a,Σ t:Fin 3,Fin (u.n i t)
abbrev Link:=Σ i:Fin a,Fin (u.h i) × Bool
abbrev Event:=Σ x:u.Point,Fin (u.h x.1)
def blk (x:u.Point):Fin a:=x.1
def tag (x:u.Point):Fin 3:=x.2.1
def num (x:u.Point):ℕ:=x.2.2.val
def atPos (i:Fin a) (t:Fin 3):Fin (u.n i t)↪u.Point:=
  ⟨fun j=>⟨i,t,j⟩,by intro j k eq;simpa using eq⟩
def start (i:Fin a) (t:Fin 3) (ht:t≠2):Fin (u.h i)↪Fin (u.n i t):=
  Fin.castLEEmb (by have:=u.last i;have:=u.plenty i t ht;omega)
def L (i:Fin a) (j:Fin (u.h i)):u.Point:=u.atPos i 0 (u.start i 0 (by decide) j)
def R (i:Fin a) (j:Fin (u.h i)):u.Point:=u.atPos i 1 (u.start i 1 (by decide) j)
def star (i:Fin a):u.Point:=u.atPos i 2 ⟨0,by rw [u.one];decide⟩

theorem extP {x y:u.Point} (i:u.blk x=u.blk y) (t:u.tag x=u.tag y) (v:u.num x=u.num y):x=y:=by
  rcases x with ⟨k,t₁,j⟩
  rcases y with ⟨k',t₂,j'⟩
  change k=k' at i
  change t₁=t₂ at t
  subst k' t₂
  rw [show j=j' from Fin.ext v]

def head: u.Link→u.Point
  | ⟨i,j,false⟩=>u.L i j
  | ⟨i,j,true⟩=>u.R i j
def pick (i:Fin a) (j:Fin (u.h i)):Fin a:=if j.val<u.v i then B i else A i
def place (i:Fin a) (t:Fin 3) (ht:t≠2) (k:ℕ) (hk:k<2*u.D):u.Point:=
  u.atPos i t ⟨u.D+k,by have:=u.plenty i t ht;omega⟩

def tail: u.Link→u.Point
  | ⟨i,j,false⟩=>u.place (next59 i) 1 (by decide) j.val (by have:=u.last i;omega)
  | ⟨i,j,true⟩=>if j.val<u.v i then u.place (A i) 0 (by decide) j.val (by have:=u.last i;omega)
    else u.place (B i) (sel a) (by unfold sel;split<;>decide) (u.D+j.val) (by have:=u.last i;omega)

end Plan
#print axioms routes
end
end RectangularH3.U2Jan.Split
