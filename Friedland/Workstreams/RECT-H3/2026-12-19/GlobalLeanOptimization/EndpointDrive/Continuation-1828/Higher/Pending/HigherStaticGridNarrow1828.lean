import HigherStaticNativeInputs1828
import SharedSpineCase3aFormula4AtNativePoint

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial RectangularH3.LowDeficit

theorem higher_static_grid_of_actual_raw_open1759
    {a b c k : ℕ} (hs : Strict a b c)
    (hEpos : L a b < deficit a b c) (hEbound : deficit a b c ≤ 2 * L a b)
    (hEc : deficit a b c < c)
    (hOpp :
      let Lq : ℚ := L a b
      let f : ℚ := (deficit a b c - L a b : ℕ)
      (1+f/Lq)*(1/(1-Lq/c)+f/Lq) ≤ (k:ℚ)*(f/Lq))
    (rawOpen :
      let r := expected a b c
      let E := deficit a b c
      let f := E - L a b
      let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
      ∀ (pa : Fin a) (pb : Fin b) (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ),
        Q ≠ 0 → Nonempty (@HigherActualRawGS1732 Z a b r k E f pa pb
          ⟨Sum.inl,Sum.inl_injective⟩ Q)) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra hn
  obtain ⟨P⟩ := higher_static_native_inputs_of_raw_open1828 hs hEpos hEc rawOpen hn
  let : Fintype P.q := P.fq
  let : Fintype P.I := P.fI
  have ha := hs.first
  have hab := hs.ordered₁
  have hL : L a b = (a-1)+(b-1) := by unfold L; omega
  let E := deficit a b c
  let f := E-L a b
  have hLc : (a-1)+(b-1) < c := by omega
  have hLpos : 0 < (a-1)+(b-1) := by omega
  have hfpos : 0 < f := by dsimp only [f,E]; omega
  have hfL : f ≤ (a-1)+(b-1) := by dsimp only [f,E]; omega
  obtain ⟨hE,hν0,hν,hσ⟩ := actual_case3a_defect_and_slack hs
    P.x P.y P.z (fun _ => rawPairZeroChart P.pa P.pb) P.hRadial hn
  rw [hL] at hσ
  have hBudget : E = (a-1)+(b-1)+f := by dsimp only [f,E]; omega
  have hI := actual_case3a_formula4_at_native_point
    (m := P.m) (E := E) (H := P.H) (k := k) (s := P.s) (j := P.j) (f := f)
    P.x P.y P.z (fun _ => P.pa) (fun _ => P.pb)
    (fun i => (P.hxy i).1) (fun i => (P.hxy i).2) P.N P.er P.ec P.hPivot P.hN
    P.hMax P.hMaxN P.hp P.hpC P.keep P.out (fun _ => P.bU) P.rows P.hOut P.hW P.hWmax
    hLpos hLc hfpos hfL P.hw hν0 P.hDepth hBudget P.hps P.hK
    P.hLocalDim P.hRad hE P.hEH hν hσ
  have hRev : (1+(f:ℚ)/(L a b:ℚ))*(1/(1-(L a b:ℚ)/c)+(f:ℚ)/(L a b:ℚ)) ≤
      (k:ℚ)*((f:ℚ)/(L a b:ℚ)) := hOpp
  rw [hL] at hRev
  exact not_lt_of_ge hRev hI

#print axioms higher_static_grid_of_actual_raw_open1759
end RectangularH3.SharedSpine.Literal
