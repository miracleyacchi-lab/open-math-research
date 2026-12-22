import PureNumericRoster1858
namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

def A (h : ℕ) := h+h+1
def Y (h : ℕ) (i : Fin (A h)) : ℕ :=
  if h%2=0 then (if i.val<h then if i.val%2=0 then 2 else 0 else 2)
  else (if i.val<h then 1 else if (i.val-h)%2=0 then 1 else 3)
def D (h : ℕ) (i : Fin (A h)) : Fin 2 := if i.val<h then 0 else 1
def n (h : ℕ) (j : Fin 2) := if j.val=0 then h else h+1
def w (j : Fin 2) := 1+2*j.val

def Shape (h : ℕ) : Prop :=
  (∀ i, Y h i≤3) ∧
  (∀ i, Y h i+Y h (finRotate (A h) i)=1+w (D h i)) ∧
  (∀ g, let V:=Y h ((finRotate (A h)).symm g); if 1≤g.val ∧ g.val≤h then Y h g+V=2 else Y h g+V=4 ∧ 1≤Y h g) ∧
  ((∑ i,Y h i)=3*h+2) ∧
  ∀ j, (Fintype.card { i : Fin (A h) // D h i=j } = n h j) ∧
    ((∑ i : { i : Fin (A h) // D h i = j }, Y h i.val) = if j.val=0 then h else 2*(h+1))

theorem outer_odd_t4_shape_check2333 : ∀ h : Fin 24, 12≤h.val → Shape h.val := by
  unfold Shape
  decide +kernel

theorem outer_odd_t4_shape2333 {h : ℕ} (hle:12≤h)(hhi:h≤23) : Shape h :=
  outer_odd_t4_shape_check2333 ⟨h,by omega⟩ hle

noncomputable def classEquiv (h : ℕ) (hle:12≤h)(hhi:h≤23) (j : Fin 2) :
    Fin (n h j) ≃ { i : Fin (A h) // D h i=j } :=
  (Fintype.equivFinOfCardEq ((outer_odd_t4_shape2333 hle hhi).2.2.2.2 j).1).symm

#print axioms outer_odd_t4_shape2333
end RectangularH3.EarlyTransport46.OuterOddT4
