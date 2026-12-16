import Mathlib.Tactic.Ring

/-! An exact criterion for a separate-budget split, independent of
any tensor-rank or incidence hypotheses. In particular it can rule out
an entire proof strategy without claiming failure of the target. -/
namespace RectangularH3.Middle36.Farey
variable {L E c R s t r m h : ℕ}

/-- A nontrivial two-block allocation of R owners. -/
def Allocation (L E c R : ℕ) :=
  ∃ t r, 0<t ∧ t<c ∧ r≤R ∧ E*t≤r*L ∧ E*(c-t)≤(R-r)*L

/-- Choose the side whose owner density is not above average.
The determinant v=Rt-cr must be positive. From Rm=ch+1, one has
mv ≡ t (mod c), hence t ≤ mv. -/
theorem low_side (hinv : R*m=c*h+1) (hs : R*L=E*c+s)
    (ht : 0<t) (htc : t<c) (hlo : c*r≤R*t) (hp : E*t≤r*L) :
    L≤s*m := by
  let v := R*t-c*r
  have hv : v+c*r=R*t := Nat.sub_add_cancel hlo
  have hw : m*v+c*(m*r)=c*(h*t)+t := by
    calc
      _ = m*(v+c*r) := by ring
      _ = R*m*t := by rw [hv];ring
      _ = _ := by rw [hinv];ring
  have h₁ : m*r≤h*t := by
    by_contra hne
    have hh := Nat.mul_le_mul_left c (show h*t+1≤m*r by omega)
    rw [Nat.mul_succ] at hh
    omega
  have h₂ : t≤m*v := by have := Nat.mul_le_mul_left c h₁;omega
  have hv' : 0<v := by
    by_contra hne
    rw [show v=0 by omega,Nat.mul_zero] at h₂
    omega
  have h₃ : L*v+c*(r*L)=c*(E*t)+s*t := by
    calc
      _ = L*(v+c*r) := by ring
      _ = R*L*t := by rw [hv];ring
      _ = _ := by rw [hs];ring
  have h₄ : L*v≤s*t := by have := Nat.mul_le_mul_left c hp;omega
  apply Nat.le_of_mul_le_mul_right _ hv'
  rw [Nat.mul_assoc]
  exact h₄.trans (Nat.mul_le_mul_left s h₂)

theorem forward (hinv : R*m=c*h+1) (hs : R*L=E*c+s)
    (g : Allocation L E c R) : L≤s*m := by
  obtain ⟨t,r,ht,htc,_,hl,hr⟩ := g
  by_cases he : c*r≤R*t
  · exact low_side hinv hs ht htc he hl
  have he' : c*(R-r)≤R*(c-t) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm c R]
    omega
  exact low_side hinv hs (by omega : 0<c-t) (by omega) he' hr

theorem inverse_width (hinv : R*m=c*h+1) (hs : R*L=E*c+s)
    (_hm : 0<m) (hmc : m<c) (hl : L≤s*m) :
    h≤R ∧ E*m≤h*L ∧ E*(c-m)≤(R-h)*L := by
  have hc : 0<c := by omega
  have hr : h≤R := by
    apply Nat.le_of_mul_le_mul_left _ hc
    have := Nat.mul_le_mul_left R hmc.le
    rw [Nat.mul_comm c R]
    omega
  have h₁ : c*(h*L)+L=c*(E*m)+s*m := by
    calc
      _ = (c*h+1)*L := by ring
      _ = R*L*m := by rw [←hinv];ring
      _ = _ := by rw [hs];ring
  have h₂ : E*m≤h*L := by apply Nat.le_of_mul_le_mul_left _ hc;omega
  have h₃ : h*L≤E*m+s := by
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [Nat.mul_add,Nat.mul_comm c s]
    have := Nat.mul_le_mul_left s hmc.le
    omega
  refine ⟨hr,h₂,?_⟩
  rw [Nat.mul_sub,Nat.sub_mul]
  omega

/-- A single modular inverse replaces all integer cuts. The complementary
orientation never needs another inverse. No sufficiency claim about
actual geometric charts is contained in this equivalence. -/
theorem allocation_iff (hinv : R*m=c*h+1) (hs : R*L=E*c+s)
    (hm : 0<m) (hmc : m<c) :
    Allocation L E c R ↔ L≤s*m :=
  ⟨forward hinv hs,fun hl => ⟨m,h,hm,hmc,inverse_width hinv hs hm hmc hl⟩⟩

#print axioms low_side
#print axioms inverse_width
#print axioms allocation_iff
end RectangularH3.Middle36.Farey
