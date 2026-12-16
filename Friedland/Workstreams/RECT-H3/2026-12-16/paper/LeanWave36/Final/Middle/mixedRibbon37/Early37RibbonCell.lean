import Early35Ribbon
import WideBalanceFinal36
import WideHighRates36

/-! Mixed-slope cells. The label count R belongs to the whole assembly;
a mark on a different tile supplies one genuine complementary arm.
The owner counts on different tiles need not be proportional. -/
namespace RectangularH3.Middle37.Cells
open Split26 Wide29 Middle34
variable {a b c R q s p w d k y n u v m : ℕ}

theorem transpose (f : Fits a b R q p) : Fits b a R q p := by
  intro h
  exact realized_bc (realized_ab (realized_bc (f h)))

/-- Stable excess tails, without q≤a, and without q|c or p|R. -/
theorem excess (hq : 0<q) (ha : s+2≤a) (hw : w≤b)
    (seed : ∃ y : ℕ, (q*a-(q+s))*w=(q+s)*(a-2)+q*(q+s+y) ∧
      NatRealized a q w (q+s) 0 y 0)
    (hc : (q*a-(q+s))*b≤(q+s)*(a-2)+q*R) : Fits a b R q (q+s) := by
  intro _
  obtain ⟨y,he,g⟩ := seed
  let D := q*a-(q+s)
  have hp : q+s≤q*a := by
    have h₁ := Nat.mul_le_mul_left q ha
    have h₂ : s≤q*s := Nat.le_mul_of_pos_left _ hq
    rw [Nat.mul_add] at h₁
    omega
  have hd : D+(q+s)=a*q := by rw [Nat.mul_comm a q];exact Nat.sub_add_cancel hp
  have h₀ := (Nat.mul_le_mul_left (q*a-(q+s)) hw).trans hc
  rw [he] at h₀
  have hy : q+s+y≤R :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h₀) hq
  have h₁ : D*(b-w)≤q*(R-(q+s+y)) := by
    unfold D
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have f := Poles.excess_band hq ha hd h₁
  have H := realized_nat_split a q w (b-w) (q+s) 0 0 0 y (R-(q+s+y)) 0 g
    (by rw [Nat.zero_add];exact f)
  rw [Nat.add_sub_of_le hw,show y+(R-(q+s+y))=R-(q+s) by omega] at H
  exact H

theorem low (hd : 2≤d) (hs : 1≤s) (hsd : s≤d)
    (hq : s+2≤q) (hmod : q%s≤q/s+1) (ha : a=d+2+q*k)
    (hw : d*(q-1)≤b) (hc : (q*a-(q+s))*b≤(q+s)*(a-2)+q*R) :
    Fits a b R q (q+s) := by
  have g := ribbon_lift_of hd hs hq (balanced_hinge hd hs hsd hq hmod) k
  rw [←ha] at g
  exact excess (by omega) (by omega) hw g hc

theorem large_core (hq : 4≤q) (hs : q≤s) (hb : 2*s+2≤b) :
    ∃ w : ℕ, w≤b ∧ q≤w ∧ q+(q+s)≤w*q ∧ ∃ y : ℕ,
      (q*(s+2)-(q+s))*w=(q+s)*(s+2-2)+q*(q+s+y) ∧
      NatRealized (s+2) q w (q+s) 0 y 0 := by
  have H := high_seed hq hs (le_refl 1) (by rw [Nat.one_mul];omega) hb
  rw [Nat.one_mul] at H
  obtain ⟨W,hw,hd,G⟩ := H
  by_cases h : q≤W
  · exact ⟨W,hw,h,hd,G⟩
  obtain ⟨y,hy,g⟩ := G
  let D := q*(s+2)-(q+s)
  have hD : q+(q+s)≤q*(s+2) := by
    have := Nat.le_mul_of_pos_left s (by omega : 0<q)
    rw [Nat.mul_add];omega
  have hD' : q≤D := by unfold D;omega
  have h₁ : D+(q+s)=(s+2)*q := by
    rw [Nat.mul_comm (s+2)];unfold D;omega
  have h₂ : NatRealized (s+2) q q 0 0 D (q+s) :=
    Poles.arm_band (by omega) (by omega) hD' h₁ (by omega) (Nat.mul_comm _ _).le
  have J := realized_nat_split (s+2) q W q (q+s) 0 0 0 y D 0 g
    (by rw [Nat.zero_add];exact h₂)
  refine ⟨W+q,by omega,by omega,hd.trans (Nat.mul_le_mul_right q (by omega)),
    y+D,?_,J⟩
  rw [Nat.mul_add _ W q,hy]
  unfold D
  ring

theorem high (hq : 4≤q) (hs : q≤s) (hb : 2*s+2≤b) (ha : a=s+2+q*k)
    (hc : (q*a-(q+s))*b≤(q+s)*(a-2)+q*R) : Fits a b R q (q+s) := by
  obtain ⟨W,hw,hW,hd,y,hy,g⟩ := large_core hq hs hb
  let D := W*q-(q+s)
  have hj : D+(q+s)=W*q := Nat.sub_add_cancel (by omega)
  have hD : q+s≤q*(s+2) := by
    have := Nat.le_mul_of_pos_left s (by omega : 0<q)
    rw [Nat.mul_add];omega
  have C := raise_height (by omega) hW (by omega) hj (by omega) g k
  have J := lifted_cost (by omega) hD hj hy k
  rw [←ha] at C J
  exact excess (by omega) (by omega) hw ⟨_,J,C⟩ hc

/-- d=2+((a-4) mod q) is the least d≥2 in its residue class. -/
def New (a b R q s : ℕ) : Prop :=
  let d := 2+(a-4)%q
  (q*a-(q+s))*b≤(q+s)*(a-2)+q*R ∧
  ((4≤a ∧ 1≤s ∧ s+2≤q ∧ s+2≤a ∧ s*s≤q ∧ d*(q-1)≤b) ∨
   (1≤s ∧ s≤d ∧ s+2≤q ∧ q%s≤q/s+1 ∧ a=d+2+q*((a-4)/q) ∧ d*(q-1)≤b) ∨
   (4≤a ∧ 1≤s ∧ s+2≤a ∧ s+2≤q ∧ q%s≤q/s+1 ∧ (a-2)*(q-1)≤b) ∨
   ((s+1)*(s+2)+1≤q ∧ a=3+q*((a-3)/q) ∧ q≤a ∧ q-1≤b) ∨
   (4≤q ∧ q≤s ∧ 2*s+2≤b ∧ a=s+2+q*((a-s-2)/q)))

instance (a b R q s : ℕ) : Decidable (New a b R q s) := by unfold New;infer_instance

theorem New.fits (h : New a b R q s) : Fits a b R q (q+s) := by
  obtain ⟨hc,g⟩ := h
  rcases g with ⟨ha,hs,hq,ha',hu,hw⟩|⟨hs,hd,hq,hm,ha,hw⟩|⟨ha₀,hs,ha,hq,hm,hw⟩|
      ⟨hs,ha,hq,hw⟩|⟨hq,hs,hb,ha⟩
  · exact excess (by omega) ha' hw (ribbon_anchor ha hs hq hu) hc
  · exact low (by omega) hs hd hq hm ha hw hc
  · exact low (d:=a-2) (k:=0) (by omega) hs (by omega) hq hm
      (by rw [Nat.mul_zero];omega) hw hc
  · exact Middle35.Ribbon.cell hs ha hq hw hc
  exact high hq hs hb ha hc

def Accept (a b R q p : ℕ) :=
  Allowed a b R q p ∨ (q≤p ∧ (New a b R q (p-q) ∨ New b a R q (p-q)))

instance (a b R q p : ℕ) : Decidable (Accept a b R q p) := by unfold Accept;infer_instance

theorem Accept.fits (h : Accept a b R q p) : Fits a b R q p := by
  rcases h with h|⟨hp,h|h⟩
  · exact h.fits
  · simpa only [Nat.add_sub_of_le hp] using h.fits
  simpa only [Nat.add_sub_of_le hp] using transpose h.fits

theorem assembly (f : Accept a b R q p) (g : Accept a b R u v)
    (hw : q*n+u*m=c) (hr : p*n+v*m≤R) : GridSpan a b c R := by
  rw [←hw]
  exact ((f.fits.copies n).add (g.fits.copies m)).grid hr

#print axioms transpose
#print axioms excess
#print axioms large_core
#print axioms high
#print axioms New.fits
#print axioms assembly
end RectangularH3.Middle37.Cells
