import WideArm34
import WideArithmetic29
import SplitGridBridge26
import PlateauEndpoint

/-! No residue-indexed seed table: one exact chart per block size covers
every remaining C-width. The actual marked core is still required. -/
namespace RectangularH3.Wide29
open Split26
variable {a b c D q p R w t u k n : ℕ}

/-- Actual marked chart at the exact integer filling threshold. -/
def Core (a q p R t : ℕ) : Prop :=
  ∃ w y : ℕ, p*t+y≤R ∧ (q*a-p)*w=p*(a-2)+q*(p*t+y) ∧
    NatRealized a (q*t) w (p*t) 0 y 0

def tailCap (a q p R : ℕ) := (p*(a-2)+q*R)/(q*a-p)

/-- Arbitrary-width tails in the stable band require only the precise
capacity inequality. No divisibility of the tail length is assumed. -/
theorem Core.extend (hq : 0<q) (hqa : q≤a) (hp : q≤p) (hD : q≤q*a-p)
    (H : Core a q p R t) : Block a (tailCap a q p R) q p R t := by
  obtain ⟨w,y,hy,h,G⟩ := H
  let C := tailCap a q p R
  let D := q*a-p
  have h₀ : 0<D := hq.trans_le hD
  have h₁ : D*C≤p*(a-2)+q*R := Nat.mul_div_le _ _
  have h₂ : D*w≤p*(a-2)+q*R := h.le.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left q hy) _)
  have hw : w≤C := (Nat.le_div_iff_mul_le h₀).mpr (by rwa [Nat.mul_comm])
  have h₃ : D*(C-w)≤q*(R-(p*t+y)) := by
    rw [Nat.mul_sub,Nat.mul_sub]
    change D*w=_ at h
    omega
  have h₄ : D+p=a*q := by rw [Nat.mul_comm a q];unfold D;omega
  have g := pure_cross (Poles.arm_band hq hqa hD h₄ hp h₃) t
  have J := realized_nat_split a (q*t) w (C-w) (p*t) 0 0 0 y (R-(p*t+y)) 0 G
    (by rw [Nat.zero_add];exact g)
  rw [Nat.add_sub_of_le hw,show y+(R-(p*t+y))=R-p*t by omega] at J
  exact J

/-- Two consecutive exact core sizes, instead of two complete lists
of all q tail residues. -/
theorem chart_two (hq : 0<q) (hqa : q≤a) (hp : q≤p) (hD : q≤q*a-p)
    (ht : 0<t) (hn : t*(t-1)≤n) (h₀ : Core a q p (p*n) t)
    (h₁ : Core a q p (p*n) (t+1)) :
    NatRealized a (q*n) (tailCap a q p (p*n)) (p*n) 0 0 0 := by
  obtain ⟨i,j,he⟩ := coin ht hn
  have he' : p*(t*i+(t+1)*j) ≤ p*n := by rw [←he]
  have hl : p*(t*i)≤p*n := by rw [Nat.mul_add p (t*i)] at he';omega
  have hr : p*((t+1)*j)≤p*n := by rw [Nat.mul_add p (t*i)] at he';omega
  have H := block_add (block_repeat (h₀.extend hq hqa hp hD) i hl)
    (block_repeat (h₁.extend hq hqa hp hD) j hr) he'
  rw [←he] at H
  unfold Block at H
  rwa [Nat.sub_self] at H

theorem grid_two (hq : 0<q) (hqa : q≤a) (hp : q≤p) (hD : q≤q*a-p)
    (ht : 0<t) (hn : t*(t-1)≤n) (h₀ : Core a q p (p*n) t)
    (h₁ : Core a q p (p*n) (t+1))
    (hc : (q*a-p)*c≤p*(a-2)+q*(p*n)) :
    GridSpan a (q*n) c (p*n) := by
  have hw : c≤tailCap a q p (p*n) :=
    (Nat.le_div_iff_mul_le (hq.trans_le hD)).mpr (by rwa [Nat.mul_comm])
  exact grid_of_complex (span_project_last hw (complex_of_grid
    (grid_of_realized (chart_two hq hqa hp hD ht hn h₀ h₁))))

#print axioms Core.extend
#print axioms chart_two
#print axioms grid_two
end RectangularH3.Wide29
