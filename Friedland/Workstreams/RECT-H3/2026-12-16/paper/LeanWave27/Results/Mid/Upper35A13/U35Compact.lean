import U35Coverage

namespace RectangularH3.SplitBatch27.Upper35

def upper (a b : Nat) := (a*b*(a+b-2))/(3*(a+b-2)-5)

def loop (a b : Nat) : Nat → List Nat
  | 0 => []
  | j+1 =>
    match need a b (3*b+j+1) with
    | none => loop a b j
    | some z => z :: loop a b j

def compact (a : Nat) : Nat → List Nat
  | 0 => []
  | j+1 => let b := j+35; loop a b (upper a b-3*b) ++ compact a j

theorem mem_loop {a b d z n : Nat} (h : need a b d = some z)
    (hd : 3*b<d) (hh : d≤3*b+n) : z ∈ loop a b n := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [loop]
    by_cases hj : d = 3*b+j+1
    · rw [← hj,h]
      exact List.mem_cons_self
    have hm := ih (by omega)
    split
    · exact hm
    · exact List.mem_cons_of_mem _ hm

theorem mem_compact {a b d z n : Nat} (h : need a b d = some z)
    (hd : 3*b<d) (hh : d≤upper a b) (hb : 35≤b) (hu : b<n+35) :
    z ∈ compact a n := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [compact]
    apply List.mem_append.mpr
    by_cases hbj : b=j+35
    · subst b
      exact Or.inl (mem_loop h hd (by omega))
    exact Or.inr (ih (by omega))

def matchMerged : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | z::zs, xs, ys =>
    match xs with
    | [] => (z::zs) == ys
    | x::xt =>
      if z == x then matchMerged zs xt ys
      else match ys with
        | [] => false
        | y::yt => z == y && matchMerged zs (x::xt) yt

theorem matchMerged_sound {zs xs ys : List Nat} (hs : matchMerged zs xs ys = true)
    {z : Nat} (hz : z ∈ zs) : z ∈ xs ∨ z ∈ ys := by
  induction zs generalizing xs ys with
  | nil => exact False.elim (List.not_mem_nil hz)
  | cons u us ih =>
    cases xs with
    | nil =>
      rw [matchMerged] at hs
      exact Or.inr (beq_iff_eq.mp hs ▸ hz)
    | cons x xt =>
      rw [matchMerged.eq_def] at hs
      dsimp only at hs
      simp only [List.mem_cons] at hz ⊢
      by_cases hh : u = x
      · subst u
        simp only [beq_self_eq_true,if_true] at hs
        rcases hz with h|h
        · exact Or.inl (Or.inl h)
        rcases ih hs h with h'|h'
        · exact Or.inl (Or.inr h')
        exact Or.inr h'
      simp only [beq_iff_eq,hh,if_false] at hs
      cases ys with
      | nil => contradiction
      | cons y yt =>
        simp only [Bool.and_eq_true,beq_iff_eq] at hs
        rcases hz with h|h
        · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans hs.1)))
        rcases ih hs.2 h with h'|h'
        · exact Or.inl (List.mem_cons.mp h')
        exact Or.inr (List.mem_cons_of_mem _ h')

theorem compact_routes {a : Nat} {xs ys : List Nat} (hx : Batch xs) (hy : Batch ys)
    (hc : matchMerged (compact a 30) xs ys = true) {z : Nat} (hz : z ∈ compact a 30) :
    Routed z :=
  (matchMerged_sound hc hz).elim hx.one hy.one

#print axioms compact_routes
#print axioms mem_compact
end RectangularH3.SplitBatch27.Upper35
