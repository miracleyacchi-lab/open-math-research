import Mathlib.Data.Nat.Basic
namespace RectangularH3.FiveOwnerNat
/-- The capacity for one leg of (89), j = k - 1. -/
def V (a j d q : ℕ) := min (a-d) (a-(1+(j+1-q)*(d-1)))

def P (a j d q : ℕ) := min (V a j d q) (min q j)

def U (a j d q : ℕ) := min (V a j d q) (a-(j+1))

def H (a j d q : ℕ) := min (V a j d q) (P a j d q+U a j d q)

/-- After removing a column of maximal height d there are x tall and y
short columns. These are the three cut capacities for two integral supplies. -/
def after (d x y : ℕ) (f:ℕ→ℕ) := x*f d+y*f (d-1)

def Feasible (a b E j : ℕ) : Prop :=
  let d:=(E+j)/b+1
  let x:=(E+j)%b
  let y:=b-(x+1)
  let need:=j*d*(a-(j+1))
  2≤d ∧ d≤a ∧
  1+(j+1-d)*(d-1)≤a ∧
  (0<y → 1+(j+1-(d-1))*(d-1)≤a) ∧
  j*j≤after d x y (P a j d) ∧
  need≤after d x y (U a j d) ∧
  j*j+need≤after d x y (H a j d)

/-- Literal capacities of one tall or short column, for the same five
owners in U2 and U4. At d=2 through 7 every original reserve is at least
a-7 and each private leg carries at least one unit. -/
private theorem five_column_bounds (a d q:ℕ)(ha:8≤a)(low:2≤d)(hi:d≤7)(kind:q=d ∨ q=d-1):
    1+(5-q)*(d-1)≤7 ∧ 1≤P a 4 d q ∧ a-7≤U a 4 d q ∧ a-7≤H a 4 d q:=by
  have ds:d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7:=by omega
  rcases ds with h|h|h|h|h|h <;> subst d <;> rcases kind with rfl|rfl <;>
    simp [P,U,H,V] <;> omega

/-- Five real owners: no external row certificate, no enumeration over b
and no unproved bank is supplied. Shared by low-deficit U2 and high U4. -/
theorem u2_u4_five_owner_quota_from_the_literal_balanced_height_and_the_three_native_natural_budgets_dec27
    (a b E:ℕ)(ha:8≤a)(low:2≤(E+4)/b+1)(hi:(E+4)/b+1≤7)
    (slots:16≤b-1)(mass:4*((E+4)/b+1)*(a-5)+16≤(b-1)*(a-7)):
    Feasible a b E 4:=by
  let d:=(E+4)/b+1
  let x:=(E+4)%b
  let y:=b-(x+1)
  have hb:0<b:=by omega
  have xb:x<b:=Nat.mod_lt _ hb
  have xy:x+y=b-1:=by dsimp only [y];omega
  have leg(q:ℕ)(hq:q=d ∨ q=d-1):=five_column_bounds a d q ha low hi hq
  have big:=leg d (Or.inl rfl)
  have little:=leg (d-1) (Or.inr rfl)
  have amount (n:ℕ)(f:ℕ→ℕ)(b0:n≤f d)(s0:n≤f (d-1)):(b-1)*n≤after d x y f:=by
    calc (b-1)*n = x*n+y*n := by rw [←Nat.add_mul,xy]
         _ ≤ after d x y f := Nat.add_le_add (Nat.mul_le_mul_left x b0) (Nat.mul_le_mul_left y s0)
  have fP:16≤after d x y (P a 4 d):=by
    have pay:=amount 1 (P a 4 d) big.2.1 little.2.1
    simp only [Nat.mul_one] at pay
    exact Nat.le_trans slots pay
  have fU:=amount (a-7) (U a 4 d) big.2.2.1 little.2.2.1
  have fH:=amount (a-7) (H a 4 d) big.2.2.2 little.2.2.2
  change 2≤d ∧ d≤a ∧ 1+(5-d)*(d-1)≤a ∧ (0<y→1+(5-(d-1))*(d-1)≤a) ∧
    16≤after d x y (P a 4 d) ∧ 4*d*(a-5)≤after d x y (U a 4 d) ∧
    16+4*d*(a-5)≤after d x y (H a 4 d)
  change 4*d*(a-5)+16≤(b-1)*(a-7) at mass
  have dla:d≤a:=Nat.le_trans (show d≤7 from hi) (by omega)
  exact ⟨low,dla,Nat.le_trans big.1 (by omega),fun _=>Nat.le_trans little.1 (by omega),fP,
    Nat.le_trans (show 4*d*(a-5)≤(b-1)*(a-7) by omega) fU,by omega⟩

/-- On the original U2 medium/wide cone this entire physical quota is
automatic. Only the actual paper integer Test for the same point is left. -/
theorem u2_five_original_owner_quota_is_automatic_for_every_width_at_least_sixty_five_and_deficit_between_one_and_three_widths_dec27
    (a b E:ℕ)(ha:8≤a)(hb:65≤b)(hE:b≤E)(cap:E≤3*b):Feasible a b E 4:=by
  let d:=(E+4)/b+1
  have pos:0<b:=by omega
  have dlow:2≤d:=by
    have hh:1≤(E+4)/b:= (Nat.le_div_iff_mul_le pos).mpr (by omega)
    dsimp only [d];omega
  have dhi:d≤4:=by
    have hh:(E+4)/b<4:=(Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    dsimp only [d];omega
  apply u2_u4_five_owner_quota_from_the_literal_balanced_height_and_the_three_native_natural_budgets_dec27 a b E ha dlow (by change d≤7;omega) (by omega)
  change 4*d*(a-5)+16≤(b-1)*(a-7)
  have m0:4*d*(a-5)≤16*(a-5):=Nat.mul_le_mul_right _ (by omega)
  have m1:16*(a-5)+16≤64*(a-7):=by omega
  have m2:64*(a-7)≤(b-1)*(a-7):=Nat.mul_le_mul_right _ (by omega)
  omega
end RectangularH3.FiveOwnerNat
