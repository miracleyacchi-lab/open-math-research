import U2Prices19
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {a b c d e l m j r : Nat}
namespace Hall19
def V (a j d q : Nat) := min (a-d) (a-(1+(j+1-q)*(d-1)))

def P (a j d q : Nat) := min (V a j d q) (min q j)

def U (a j d q : Nat) := min (V a j d q) (a-(j+1))

def H (a j d q : Nat) := min (V a j d q) (P a j d q+U a j d q)

/-- After removing a column of maximal height d there are x tall and y
short columns. These are the three cut capacities for two integral supplies. -/
def after (d x y : Nat) (f:Nat→Nat) := x*f d+y*f (d-1)

def Feasible (a b E j : Nat) : Prop :=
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

end Hall19
/-- Supply bounds for the two adjacent column heights. -/
theorem capacities (ha : 8*j ≤ a) (jb : 13*j ≤ b) (hj : 19 ≤ j)
    (hlo : b ≤ e) (hi : 15*e ≤ 32*b) (j2 : j*j+2 ≤ e+j) :
    let D := (e+j)/b+1
    let x := (e+j)%b
    let y := b-(x+1)
    2 ≤ D ∧ D ≤ 3 ∧ j*j ≤ x*D + y*(D-1) ∧
      j*j+j*D*(a-(j+1)) ≤ (b-1)*(a-(2*j+1)) := by
  let D := (e+j)/b+1
  let x := (e+j)%b
  let y := b-(x+1)
  have bp : 0 < b := by omega
  have bot : 2 ≤ D := Nat.succ_le_succ ((Nat.le_div_iff_mul_le bp).mpr (by omega))
  have top : D ≤ 3 := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul bp).mpr (by omega))
  have xy : x+y+1 = b := by have hx : x<b := Nat.mod_lt _ bp; unfold y; omega
  have total : x+(D-1)*b = e+j := by
    dsimp only [D,x]
    rw [Nat.add_sub_cancel,Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have p : x*D+y*(D-1)+D = e+j+1 := by
    have dx := Nat.sub_add_cancel (show 1 ≤ D by omega)
    have slide := congrArg (fun z => (D-1)*z) xy
    have rise := congrArg (fun z => x*z) dx
    grind
  refine ⟨bot,top,?_,?_⟩
  · change j*j ≤ x*D+y*(D-1)
    omega
  · change j*j+j*D*(a-(j+1)) ≤ (b-1)*(a-(2*j+1))
    have n := Nat.mul_le_mul_right (a-(j+1)) (Nat.mul_le_mul_left j top)
    have k := Nat.mul_le_mul_left j (show j+3*(a-(j+1)) ≤ 6*(a-(2*j+1)) by omega)
    have w := Nat.mul_le_mul_right (a-(2*j+1)) (show 6*j ≤ b-1 by omega)
    have v1 : j*(j+3*(a-(j+1))) = j*j+j*3*(a-(j+1)) := by grind
    have v2 : j*(6*(a-(2*j+1))) = 6*j*(a-(2*j+1)) := by grind
    omega

/-- Preserve the exact x and y in the first of the three Hall inequalities. -/
theorem feasible (ha : 8*j ≤ a) (jb : 13*j ≤ b) (hj : 19 ≤ j)
    (hlo : b ≤ e) (hi : 15*e ≤ 32*b) (j2 : j*j+2 ≤ e+j) :
    Hall19.Feasible a b e j := by
  let D := (e+j)/b+1
  let x := (e+j)%b
  let y := b-(x+1)
  obtain ⟨bot,top,first,last⟩ := capacities ha jb hj hlo hi j2
  change 2 ≤ D at bot
  change D ≤ 3 at top
  change j*j ≤ x*D+y*(D-1) at first
  change j*j + j*D*(a-(j+1)) ≤ (b-1)*(a-(2*j+1)) at last
  have xy : x+y+1=b := by have hx : x<b := Nat.mod_lt _ (by omega); unfold y; omega
  have localBound (z : Nat) (low : D-1 ≤ z) (high : z ≤ D) :
      1+(j+1-z)*(D-1) ≤ a ∧ z ≤ Hall19.P a j D z ∧
      a-(2*j+1) ≤ Hall19.U a j D z ∧ a-(2*j+1) ≤ Hall19.H a j D z := by
    have cap := Nat.mul_le_mul (show j+1-z ≤ j by omega) (show D-1 ≤ 2 by omega)
    unfold Hall19.H Hall19.U Hall19.P Hall19.V
    omega
  obtain ⟨t₁,p₁,u₁,h₁⟩ := localBound D (by omega) (Nat.le_refl _)
  obtain ⟨t₂,p₂,u₂,h₂⟩ := localBound (D-1) (Nat.le_refl _) (by omega)
  have supply {f : Nat → Nat} (up : a-(2*j+1) ≤ f D) (dn : a-(2*j+1) ≤ f (D-1)) :
      (b-1)*(a-(2*j+1)) ≤ Hall19.after D x y f := by
    rw [show b-1 = x+y by omega, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ up) (Nat.mul_le_mul_left _ dn)
  exact ⟨bot,show D ≤ a by omega,t₁,fun _ => t₂,
    Nat.le_trans first (Nat.add_le_add (Nat.mul_le_mul_left x p₁) (Nat.mul_le_mul_left y p₂)),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans last (supply u₁ u₂)),Nat.le_trans last (supply h₁ h₂)⟩



/-- All scalar data needed to invoke the existing shared-cell cut for every
    w < l. The hypothesis on c is exactly the strict half of the volume bound. -/
theorem funded (ab : a ≤ b) (big : 2*b < 3*a) (hb : 501 ≤ b)
    (hl : l+2 = a+b) (eq : e=l+d) (sm : 15*d < l)
    (sum : r+e = a*b) (vol : a*b*l < (e+1)*(c+l)) (gap : e/d+7 ≤ d) :
    ∃ j, (j=e/d+4 ∨ j=e/d+3) ∧ 19 ≤ j ∧ j+1 < a ∧ 2*(j+1) ≤ b ∧
      Hall19.Feasible a b e j ∧ l<c ∧ l≤e ∧ e+((j+1)+1)≤r ∧ e≤(j+1)*(l-(j+1)+1) ∧
      e*e≤r*min d l ∧ e*e≤(j+1)*d*l ∧
      (b-(j+1)+1)*(e*e) ≤ (j+1)*(b-2*(j+1)+2)*d*l := by
  have dp : 0 < d := Nat.lt_of_lt_of_le (show 0 < 7 by decide) (Nat.le_trans (Nat.le_add_left 7 (e/d)) gap)
  obtain ⟨j,jm,hj,jb,ja,j2,sh,pr⟩ := chooseMarks ab big hb hl eq dp sm rfl gap
  have fit := feasible ja jb hj (show b≤e by omega) (by omega) j2
  have jk : (j+1)*l ≤ r := by
    have t := Nat.mul_le_mul_left (j+1) (show l ≤ 2*b by omega)
    have w := Nat.mul_le_mul_right b (show (j+1)*2+3 ≤ a by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at w
    omega
  have rm : e*e ≤ r*min d l := by
    rw [Nat.min_eq_left (show d ≤ l by omega)]
    apply Nat.le_trans pr
    rw [Nat.mul_right_comm (j+1) d l]
    exact Nat.mul_le_mul_right d jk
  have ec : l < c := by
    have bound := Nat.mul_le_mul_right b (show 6 ≤ a by omega)
    by_cases low : c ≤ l
    · have t := Nat.mul_le_mul_left (e+1) (show c+l ≤ 2*l by omega)
      have v := Nat.mul_le_mul_right l (show (e+1)*2 ≤ a*b by omega)
      rw [Nat.mul_assoc] at v
      omega
    omega
  have mass : e ≤ (j+1)*(l-(j+1)+1) := by
    have t := Nat.mul_le_mul_right (l-(j+1)+1) (show 6 ≤ j+1 by omega)
    omega
  have room : e+((j+1)+1) ≤ r := by
    have t := Nat.mul_le_mul_right l (show 6 ≤ j+1 by omega)
    omega
  refine ⟨j,jm,hj,by omega,by omega,fit,ec,by omega,room,mass,rm,pr,?_⟩
  rw [show b-(j+1)+1=b-j by omega,show b-2*(j+1)+2=b-2*j by omega]
  exact sh

#print axioms capacities
#print axioms feasible
#print axioms funded
end RectangularH3.U2Jan
