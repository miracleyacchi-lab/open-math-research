import ThirdArithmetic
namespace RectangularH3.V24Third
set_option maxHeartbeats 2500000

theorem bigger {a B _c : ℕ} (p:25*a≤a*a) (w:threshold (a*a)≤B+1) (h:¬8*a≤B+1) : False := by unfold threshold at *;omega
theorem ordered {a B _c : ℕ} (p:25≤a) (w:8*a≤B+1) (h:¬a≤B+1) : False := by omega
theorem minrank {a B _c : ℕ} (p:25≤a) (_q:a*1≤a*a) (w:threshold (a*a)≤B+1) (h:¬a≤B+1) : False := by unfold threshold at *;have := Nat.mul_le_mul_right a p;omega
theorem basepos {a B _j : ℕ} (w:threshold (a^2)≤B+1)
    (_q:Fin (B+1)→ℕ) (_ell:Fin (B+1)) (_p:1≤a^2) (h:¬0<B) : False := by unfold threshold at *;omega

end RectangularH3.V24Third
