import ThirdG8ActualSingleStar0203
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs

namespace RectangularH3.ThirdG9

/-- Exact cost for a single selected star of degree at least three.
Both ordinary directions are counted once. At rank two this uses the
already accepted min(4+d,1+2d), not a fourth bridge equation. -/
theorem g8_one_star_paid_edges0245 (n d r : ℕ) (hd : 3≤d) (hr : 2≤r) :
    g8RankDP0027 (List.replicate n false ++ true::List.replicate d false) r =
      (n+1+d)+min (2*r-1) (2*d) := by
  by_cases h2 : r=2
  · subst r
    rw [g8_actual_one_star_rank_two0203]
    omega
  have h3 : 3≤r := by omega
  rw [g8_actual_radial_prefix0203,if_neg (by omega : r≠0)]
  obtain ⟨k,rfl⟩ : ∃ k, r=k+3 := ⟨r-3,by omega⟩
  let l := List.replicate d false
  have heq : g8RankDP0027 (true::l) ((k+1)+2) =
      min (g8RankDP0027 l ((k+1)+2)+2*((k+1)+2))
        (min (g8RankDP0027 l ((k+1)+1)+((k+1)+2)+l.length)
          (g8RankDP0027 l (k+1)+1+2*l.length)) := by
    simp only [g8RankDP0027]
  change g8RankDP0027 (true::l) ((k+1)+2)+n = _
  rw [heq]
  dsimp only [l]
  simp only [g8_actual_radial_tail0203,List.length_replicate,
    show (k+1)+2≠0 by omega,show (k+1)+1≠0 by omega,show k+1≠0 by omega,if_false]
  omega

/-- The actual pattern emitted by a special source's one-star-per-donor
placement. Untouched fibres are retained and contribute their radials. -/
inductive G8SingleStarFibre0245
  | ordinary (n : ℕ)
  | picked (before degree : ℕ)

def G8SingleStarFibre0245.flags : G8SingleStarFibre0245 → List Bool
  | .ordinary n => List.replicate n false
  | .picked n d => List.replicate n false ++ true::List.replicate d false

def G8SingleStarFibre0245.degree : G8SingleStarFibre0245 → ℕ
  | .ordinary _ => 0
  | .picked _ d => d

def G8SingleStarFibre0245.legal (W : ℕ) : G8SingleStarFibre0245 → Prop
  | .ordinary _ => True
  | .picked _ d => 3≤d ∧ d≤W

theorem g8_single_star_fibre_margin0245 (f : G8SingleStarFibre0245) (r W : ℕ)
    (hr : 2≤r) (hW : 0<W) (hf : f.legal W) :
    (f.flags.length:ℚ) +
      min 1 ((2*(r:ℚ)-1)/(2*W)) * (2*f.degree) ≤ (g8RankDP0027 f.flags r:ℚ) := by
  cases f with
  | ordinary n =>
    simp [G8SingleStarFibre0245.flags,G8SingleStarFibre0245.degree,
      g8_actual_radial_tail0203,show r≠0 by omega]
  | picked n d =>
    obtain ⟨hd,hD⟩ := hf
    simp only [G8SingleStarFibre0245.flags,G8SingleStarFibre0245.degree,List.length_append,
      List.length_replicate,List.length_cons]
    rw [g8_one_star_paid_edges0245 n d r hd hr]
    push_cast
    rw [show ((2*r-1:ℕ):ℚ) = 2*(r:ℚ)-1 by
      exact_mod_cast (Nat.cast_sub (R:=ℚ) (show 1≤2*r by omega))]
    let θ : ℚ := min 1 ((2*(r:ℚ)-1)/(2*W))
    have hd0 : 0≤(2*(d:ℚ)) := by positivity
    have hWQ : (0:ℚ)<W := by exact_mod_cast hW
    have hrQ : (2:ℚ)≤r := by exact_mod_cast hr
    have hDq : (d:ℚ)≤W := by exact_mod_cast hD
    have hθ : 0≤θ := le_min zero_le_one (div_nonneg (by linarith) (by positivity))
    have hθ1 : θ≤1 := min_le_left _ _
    have hθ2 : θ ≤ (2*(r:ℚ)-1)/(2*W) := min_le_right _ _
    have hpaid₀ : θ*(2*(d:ℚ)) ≤ 2*(d:ℚ) := by
      simpa using mul_le_mul_of_nonneg_right hθ1 hd0
    have hpaid₁ : θ*(2*(d:ℚ)) ≤ 2*(r:ℚ)-1 := calc
      _ ≤ θ*(2*(W:ℚ)) := mul_le_mul_of_nonneg_left (by linarith) hθ
      _ ≤ 2*(r:ℚ)-1 := (le_div_iff₀ (by positivity : 0<2*(W:ℚ))).mp hθ2
    have hpaid := le_min hpaid₁ hpaid₀
    dsimp only [θ] at hpaid
    linarith only [hpaid]

#print axioms g8_one_star_paid_edges0245
#print axioms g8_single_star_fibre_margin0245
end RectangularH3.ThirdG9
