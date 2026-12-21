import CentralIntervalChecker2320
import Mathlib.Data.Nat.Basic

namespace RectangularH3.V21Windows

def sideL (a b : ℕ) : ℕ := a+b-2

def centralE (a b t : ℕ) : ℕ := a*b*sideL a b/(2*sideL a b+t)

def centralS (a b t : ℕ) : ℕ := centralE a b t / sideL a b

theorem centralS_eq_ratio2320 {a b t : ℕ} (hL : 0<sideL a b) :
    centralS a b t = a*b/(2*sideL a b+t) := by
  unfold centralS centralE
  rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ hL]

theorem centralS_lower_corner2320 {a B b t U : ℕ} (ha : 2≤a)
    (hB : 0<B) (hBb : B≤b) (htU : t≤U) :
    centralS a B U ≤ centralS a b t := by
  have hL₀ : 0<sideL a B := by unfold sideL; omega
  have hL₁ : 0<sideL a b := by unfold sideL; omega
  rw [centralS_eq_ratio2320 hL₀, centralS_eq_ratio2320 hL₁]
  let s := a*B/(2*sideL a B+U)
  have hh : s*(2*sideL a B+U)≤a*B := Nat.div_mul_le_self _ _
  have hs : s*2≤a := by
    have hle : 2*B≤2*sideL a B+U := by unfold sideL; omega
    apply Nat.le_of_mul_le_mul_right _ hB
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left s hle) hh
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*sideL a b+t)).mpr
  calc
    s*(2*sideL a b+t) ≤ s*(2*sideL a b+U) :=
      Nat.mul_le_mul_left s (by omega)
    _ ≤ a*b := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hBb
      have he : 2*sideL a (B+d)+U = (2*sideL a B+U)+2*d := by
        unfold sideL
        omega
      rw [he]
      simpa only [Nat.mul_add, Nat.mul_assoc] using Nat.add_le_add hh (Nat.mul_le_mul_right d hs)

/-- The first, multi-point alternative of V21's first gate. This is
integer arithmetic; its physical exit is the separate actual 8.18 proof. -/
theorem central_first_rect2320 (a : ℕ) (R : Rect) (ha : 25≤a) (hB : 0<R.b₀)
    (h₄ : 4≤centralS a R.b₀ R.t₁)
    (hbound : sideL a R.b₁ ≤ centralS a R.b₀ R.t₁*(centralS a R.b₀ R.t₁+1))
    {b t : ℕ} (h : OnRect a R b t) :
    4≤centralS a b t ∧
      (centralS a b t+1)*sideL a b - centralS a b t*(centralS a b t+1) ≤ centralE a b t := by
  rcases h with ⟨hb₀,hb₁,_,ht₁,_⟩
  have hs := centralS_lower_corner2320 (show 2≤a by omega) hB hb₀ ht₁
  refine ⟨Nat.le_trans h₄ hs, Nat.sub_le_iff_le_add.mpr ?_⟩
  have he := Nat.div_mul_le_self (centralE a b t) (sideL a b)
  change centralS a b t * sideL a b ≤ centralE a b t at he
  have hl : sideL a b ≤ sideL a R.b₁ := by unfold sideL; omega
  have hb : sideL a b ≤ centralS a b t*(centralS a b t+1) :=
    Nat.le_trans (Nat.le_trans hl hbound) (Nat.mul_le_mul hs (by omega))
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add he hb

#print axioms centralS_eq_ratio2320
#print axioms central_first_rect2320

end RectangularH3.V21Windows
