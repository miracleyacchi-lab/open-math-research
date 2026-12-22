import HigherActualT0RawOpen1759Light1828Relink1328
import HigherStaticGridOfRawOpen1759Relink1328

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal MvPolynomial

/-- Arithmetic-only t=0 HIGHER region, with the actual native-contact
geometry and exact Schubert guard fully instantiated. -/
theorem higher_actual_t0_grid1759
    {a b c k n B : ℕ} (hs : Strict a b c)
    (hka : k=3+n) (hbB : k+B=b) (hp : 3+2*n<a) (hkT : k≤B/3)
    (hCap : (a-1)*k ≤ (a-(3+2*n))*(B/3))
    (hE2 : 2*B ≤ deficit a b c) (hE3 : deficit a b c ≤ 3*B)
    (hRoom : 2*k+deficit a b c < 2*L a b)
    (hEpos : L a b < deficit a b c) (hEbound : deficit a b c ≤ 2*L a b)
    (hEc : deficit a b c < c)
    (hOpp :
      let Lq : ℚ := L a b
      let f : ℚ := (deficit a b c - L a b : ℕ)
      (1+f/Lq)*(1/(1-Lq/c)+f/Lq) ≤ (k:ℚ)*(f/Lq)) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hab := hs.ordered₁
  have hL : L a b = (a-1)+(b-1) := by unfold L; omega
  let E := deficit a b c
  let r := expected a b c
  let f := E - L a b
  have hDim : r+E=a*b := by
    have hr := (expected_pos_lt_product hs).2
    change r < a*b at hr
    have hD : E=a*b-r := rfl
    omega
  have hEF : (a-1)+(b-1)+f=E := by dsimp only [f,E]; omega
  rw [hL] at hRoom
  apply higher_static_grid_of_actual_raw_open1759 hs hEpos hEbound hEc hOpp
  dsimp only
  intro pa pb Q hQ
  exact higher_actual_t0_raw_open1759 hka hbB hp hkT hCap hE2 hE3
    hDim hEF hRoom (by omega) (by omega) pa pb ⟨Sum.inl,Sum.inl_injective⟩ Q hQ

#print axioms higher_actual_t0_grid1759
end RectangularH3.LowDeficit
