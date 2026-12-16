import Early37ScaledCell

/-! Each row certifies its full interval by one mixed-slope join. -/
namespace RectangularH3.Middle37.Dual
open Cells

structure Row where
  a : ℕ
  b : ℕ
  lo : ℕ
  hi : ℕ
  r : ℕ
  q : ℕ
  p : ℕ
  n : ℕ
  u : ℕ
  v : ℕ
  m : ℕ
  z : Route
  w : Route

def Good (x : Row) : Prop :=
  let a := x.a
  let b := x.b
  let r := x.r
  13≤a ∧ a≤24 ∧ a≤b ∧ b≤64 ∧ b<x.lo ∧ x.lo≤x.hi ∧
  x.hi<Upper a b ∧ 0<r ∧ r<a*b ∧
  (r-1)*L a b<(a*b-r+1)*x.lo ∧ (a*b-r)*x.hi≤r*L a b ∧
  r*L a b<(a*b-r)*(x.hi+1) ∧
  Permitted a b r x.q x.p x.z ∧ Permitted a b r x.u x.v x.w ∧
  x.q*x.n+x.u*x.m=x.hi ∧ x.p*x.n+x.v*x.m≤r

instance (x : Row) : Decidable (Good x) := by unfold Good;infer_instance

theorem Good.project {x : Row} (h : Good x) {t : ℕ} (hl : x.lo≤t) (hu : t≤x.hi) :
    Strict x.a x.b t ∧ expected x.a x.b t=x.r ∧ GridSpan x.a x.b t (expected x.a x.b t) := by
  obtain ⟨ha,_,hb,_,hc,_,hk,hr,hr',h₁,h₂,_,f,g,hw,hy⟩ := h
  have e : expected x.a x.b t=x.r := by
    apply (critical_plateau (by omega) hr hr'.le (by omega)).mpr
    exact ⟨h₁.trans_le (Nat.mul_le_mul_left _ hl),(Nat.mul_le_mul_left _ hu).trans h₂⟩
  refine ⟨⟨by omega,hb,by omega,by omega⟩,e,?_⟩
  rw [e]
  exact grid_of_complex (span_project_last hu (complex_of_grid (assembly_scaled f g hw hy)))

def GoodList (xs : List Row) := xs.all (fun x => decide (Good x))

theorem all_intervals {xs : List Row} (ok : GoodList xs=true)
    {x : Row} (hx : x∈xs) {t : ℕ} (hl : x.lo≤t) (hu : t≤x.hi) :
    Strict x.a x.b t ∧ expected x.a x.b t=x.r ∧ GridSpan x.a x.b t (expected x.a x.b t) :=
  Good.project (of_decide_eq_true (List.all_eq_true.mp ok x hx)) hl hu

theorem combine {xs ys : List Row} (hx : GoodList xs=true) (hy : GoodList ys=true) :
    GoodList (xs++ys)=true := by
  unfold GoodList at *
  simp [List.all_append,hx,hy]

def inRange (a b c : ℕ) (x : Row) : Bool :=
  decide (a=x.a ∧ b=x.b ∧ x.lo≤c ∧ c≤x.hi)

theorem lookup {xs : List Row} {a b c : ℕ} (ok : GoodList xs=true)
    (h : xs.any (inRange a b c)=true) : GridSpan a b c (expected a b c) := by
  obtain ⟨x,hx,hw⟩ := List.any_eq_true.mp h
  simp only [inRange,decide_eq_true_eq] at hw
  obtain ⟨rfl,rfl,hl,hu⟩ := hw
  exact (all_intervals ok hx hl hu).2.2

#print axioms Good.project
#print axioms combine
#print axioms all_intervals
#print axioms lookup
end RectangularH3.Middle37.Dual
