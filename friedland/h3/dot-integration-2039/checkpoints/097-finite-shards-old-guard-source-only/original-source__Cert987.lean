import FC954

namespace Certificate987
open FCCheck
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

def rate (a b : Nat) :=
  let v := 10*b/a
  if a≤24 then
    if 35≤v then 299 else if 30≤v then 277 else if 22≤v then 263 else
    if 20≤v then 255 else if 18≤v then 250 else if 15≤v then 230 else
    if 12≤v then 212 else 181
  else
    if 30≤v then 329 else if 25≤v then 322 else if 22≤v then 309 else
    if 20≤v then 295 else if 18≤v then 290 else if 15≤v then 267 else
    if 12≤v then 238 else 195

def first (a b:Nat) := max (3*b+1) (2*(a+b-2))
def last (a b:Nat) := a*b*rate a b/1000

def cells (a b : Nat) : Nat → Nat → Nat → Bool
  | 0,x,_ => decide (last a b < x)
  | n+1,x,data =>
    let y:=data%4096
    let j:=(data >>> 12)%64
    (bill a b x y j && (feas a b x j || fan a b x j)) &&
      cells a b n (y+1) (data >>> 18)

def rows (a b : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,data =>
    let k:=data%16
    cells a (b+n) k (first a (b+n)) (data >>> 4) &&
      rows a b n (data >>> (4+18*k))

def Done (a b n : Nat) : Prop :=
  ∀ t:Nat, b≤t → t<b+n → ∃ k data, cells a t k (first a t) data=true

theorem readRows {a b n data : Nat} (v:rows a b n data=true) : Done a b n := by
  induction n generalizing data with
  | zero => intro t h g;omega
  | succ n ih =>
    rw [rows] at v
    obtain ⟨p,q⟩:=Bool.and_eq_true _ _ |>.mp v
    intro t h g
    by_cases top:t=b+n
    · subst t;exact ⟨_,_,p⟩
    exact ih q t h (by omega)

theorem together {a b m n:Nat} (x:Done a b m) (y:Done a (b+m) n):Done a b (m+n):=by
  intro t u v
  by_cases h:t<b+m
  · exact x t u h
  exact y t (by omega) (by omega)

theorem readCells {a b n x data e:Nat}
    (v:cells a b n x data=true) (l:x≤e) (h:e≤last a b) :
    ∃ j u w, u≤e ∧ e≤w ∧ bill a b u w j=true ∧ (feas a b u j=true ∨ fan a b u j=true) := by
  induction n generalizing x data with
  | zero =>
    rw [cells] at v
    have z:last a b<x:=of_decide_eq_true v
    omega
  | succ n ih =>
    rw [cells] at v
    obtain ⟨p,q⟩:=Bool.and_eq_true _ _ |>.mp v
    obtain ⟨f,g⟩:=Bool.and_eq_true _ _ |>.mp p
    by_cases r:e≤data%4096
    · exact ⟨_,_,_,l,r,f,(Bool.or_eq_true _ _).mp g⟩
    exact ih q (by omega)

#print axioms readCells
#print axioms readRows
end Certificate987
