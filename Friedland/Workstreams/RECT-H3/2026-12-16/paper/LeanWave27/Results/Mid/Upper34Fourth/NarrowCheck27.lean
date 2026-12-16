import SplitBatch27

/-! Exact narrow strip arithmetic. Route lists are compared in decreasing
(b,c) order; merge may discard duplicates. Even an unordered or truncated
input cannot introduce a false route: there is a proof for every output. -/
namespace RectangularH3.SplitBatch27.Narrow
open Packet.Atlas

def easy (a b c : Nat) : Bool :=
  let r := rank a b c
  Nat.ble (b*c) (r + (r/a)*(b+c-2)) ||
  Nat.ble (a*c) (r + (r/b)*(a+c-2)) ||
  Nat.ble (a*b) (r + min (a/2) (min (b/2) (r/c))*(a+b-2))

def top (a b d : Nat) := min ((a-1)*(b-1)-1) ((a*b-d)*(a+b-2)/d)

def need (a b d : Nat) : Option Nat :=
  let c := top a b d
  if Nat.ble (2*(a+b-2)) (c+5) && rank a b c == a*b-d && !easy a b c
  then some (a + 32*b + 4096*c) else none

def row (a b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, d =>
    match need a b d with
    | none => row a b n (d+1)
    | some z => z :: row a b n (d+1)

def lim (a b : Nat) := a*b*(a+b-2)/(3*(a+b-2)-5)

def strip (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => let b := a+n; row a b (lim a b-3*b) (3*b+1) ++ strip a n

def needed (a : Nat) := strip a (35-a)

theorem mem_row {a b d e n z : Nat} (h : need a b d = some z)
    (hl : e ≤ d) (hu : d < n+e) : z ∈ row a b n e := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    rw [row]
    by_cases he : d=e
    · subst e
      rw [h]
      exact List.mem_cons_self
    have hg := ih (e:=e+1) (by omega) (by omega)
    split
    · exact hg
    exact List.mem_cons_of_mem _ hg

theorem mem_strip {a b d n z : Nat} (h : need a b d = some z)
    (hb : a≤b) (hb' : b<a+n) (hel : 3*b<d) (heu : d≤lim a b) :
    z ∈ strip a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [strip]
    apply List.mem_append.mpr
    by_cases hh : b=a+n
    · subst b
      exact Or.inl (mem_row h (by omega) (by omega))
    exact Or.inr (ih (by omega))

theorem mem_needed {a b d c : Nat} (hb : a≤b) (hb' : b≤34)
    (hd : 3*b<d) (hd' : d≤lim a b) (hc : 2*(a+b-2)≤c+5)
    (ht : c=top a b d) (hr : rank a b c=a*b-d) (h : easy a b c=false) :
    a+32*b+4096*c ∈ needed a := by
  apply mem_strip (d:=d) _ hb (by omega) hd hd'
  simp [need, ←ht,hr,h,hc]

def Sat (l : List Nat) : Prop := ∀ ⦃z⦄, z ∈ l → Routed z

theorem sat_of_batch {l : List Nat} (h : Batch l) : Sat l := fun _ hz => h.one hz

def part (a : Nat) (l : List Nat) := l.filter (fun z => z%32 == a)

theorem sat_part (a : Nat) {l : List Nat} (h : Batch l) : Sat (part a l) := by
  intro z hz
  exact h.one (List.mem_filter.mp hz).1

theorem sat_append {x y : List Nat} (h : Sat x) (k : Sat y) : Sat (x ++ y) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (fun hx => h hx) (fun hy => k hy)

def geq (x y : Nat) : Bool :=
  if x%4096 == y%4096 then Nat.ble y x else Nat.ble (y%4096) (x%4096)

def merge : Nat → List Nat → List Nat → List Nat
 | 0, _, _ => []
 | _+1, [], ys => ys
 | _+1, xs, [] => xs
 | n+1, x::xs, y::ys =>
   if x==y then x :: merge n xs ys
   else if geq x y then x :: merge n xs (y::ys) else y :: merge n (x::xs) ys

theorem sat_cons {x : Nat} {xs : List Nat} (h : Routed x) (k : Sat xs) : Sat (x::xs) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact h
  exact k hz

theorem sat_head {x : Nat} {xs : List Nat} (h : Sat (x::xs)) : Routed x :=
  h List.mem_cons_self

theorem sat_tail {x : Nat} {xs : List Nat} (h : Sat (x::xs)) : Sat xs :=
  fun _ hz => h (List.mem_cons_of_mem _ hz)

theorem sat_merge (n : Nat) {xs ys : List Nat} (h : Sat xs) (k : Sat ys) : Sat (merge n xs ys) := by
  induction n generalizing xs ys with
  | zero => intro z hz; simp [merge] at hz
  | succ n ih =>
    cases xs with
    | nil => exact k
    | cons x xs =>
      cases ys with
      | nil => exact h
      | cons y ys =>
        rw [merge]
        split
        · exact sat_cons (sat_head h) (ih (sat_tail h) (sat_tail k))
        split
        · exact sat_cons (sat_head h) (ih (sat_tail h) k)
        exact sat_cons (sat_head k) (ih h (sat_tail k))

theorem sat_complete {a : Nat} {xs : List Nat} (h : Sat xs)
    (he : (xs == needed a) = true) : Sat (needed a) :=
  beq_iff_eq.mp he ▸ h

#print axioms mem_needed
#print axioms sat_merge
#print axioms sat_complete
end RectangularH3.SplitBatch27.Narrow
