import ResearchVerification.Friedland.OddBorderMixedAssembly
import ResearchVerification.Friedland.OddBorderCoupledAssembly

/-! The 3- and 4-slice mixed-coordinate blocks: one old point on the
coupled coordinate, and two old points on the ordinary coordinate.
For 3 slices one ordinary pair is a singleton. -/

namespace ResearchVerification.Friedland.OddBorderSmallMixed

open scoped BigOperators
open OddBorderMixedAssembly OddBorderFreeCoordinates EvenBorderConormal

def mixedX (n : ℕ) (r : Fin 3) (i : Fin n) : ℂ :=
  if r=0 then 1 else if i.val/2=r.val-1 then 1 else 0

def mixedY (r : Fin 3) (j : Fin 2) : ℂ :=
  if r=0 then if j=0 then 1 else 0 else if j=1 then 1 else 0

/-- The ordinary-coordinate block is solved by the two separated
pairs of slice heads. -/
theorem four_detector (t : Fin 4 → ℝ) (hpos : ∀ i,0<t i)
    (hinj : Function.Injective t) :
    MixedDetector (fun i => (t i:ℂ)) (mixedX 4) mixedY mixedY := by
  intro p q v w hrel hp0 hp1 hq0 hq1
  have H0 := hp0 0
  have H1 := hp1 0
  have H2 := hq0 0
  have H3 := hq1 0
  simp [mixedX,mixedY] at H0 H1 H2 H3
  obtain ⟨hp,hq⟩ := four_coupled_zero t p q hpos hinj hrel H0 H1 H2 H3
  have ht (i j : Fin 4) (hne : i≠j) : (t i:ℂ)≠(t j:ℂ) := by
    intro he
    exact hne (hinj (by exact_mod_cast he))
  have ht2 (i j : Fin 4) (hne : i≠j) : (t i:ℂ)^2≠(t j:ℂ)^2 := by
    intro he
    have H : (t i)^2=(t j)^2 := by exact_mod_cast he
    have hh : (t i-t j)*(t i+t j)=0 := by nlinarith [H]
    have hplus : t i+t j≠0 := by linarith [hpos i,hpos j]
    have h : t i=t j := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hplus)
    exact hne (hinj h)
  have hv01 : v 0=0 ∧ v 1=0 := by
    have H := hp0 1
    have H' := hp1 1
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht 0 1 (by decide)) H H'
  have hv23 : v 2=0 ∧ v 3=0 := by
    have H := hp0 2
    have H' := hp1 2
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht 2 3 (by decide)) H H'
  have hw01 : w 0=0 ∧ w 1=0 := by
    have H := hq0 1
    have H' := hq1 1
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht2 0 1 (by decide)) H H'
  have hw23 : w 2=0 ∧ w 3=0 := by
    have H := hq0 2
    have H' := hq1 2
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht2 2 3 (by decide)) H H'
  refine ⟨hp,hq,?_,?_⟩
  · funext i
    fin_cases i
    · exact hv01.1
    · exact hv01.2
    · exact hv23.1
    · exact hv23.2
  · funext i
    fin_cases i
    · exact hw01.1
    · exact hw01.2
    · exact hw23.1
    · exact hw23.2

/-- Pad a three-slice block by a zero fourth covector. The dummy
slope is larger than every real slope, so the four-moment argument
remains injective. There are still exactly three actual old points. -/
theorem three_detector (t : Fin 3 → ℝ) (hpos : ∀ i,0<t i)
    (hinj : Function.Injective t) :
    MixedDetector (fun i => (t i:ℂ)) (mixedX 3) mixedY mixedY := by
  intro p q v w hrel hp0 hp1 hq0 hq1
  let T : Fin 4 → ℝ := ![t 0,t 1,t 2,t 0+t 1+t 2+1]
  let P : Fin 4 → ℂ := ![p 0,p 1,p 2,0]
  let Q : Fin 4 → ℂ := ![q 0,q 1,q 2,0]
  let V : Fin 4 → ℂ := ![v 0,v 1,v 2,0]
  let W : Fin 4 → ℂ := ![w 0,w 1,w 2,0]
  have ht : ∀ i,0<T i := by
    intro i
    fin_cases i
    · exact hpos 0
    · exact hpos 1
    · exact hpos 2
    · change 0<t 0+t 1+t 2+1
      linarith [hpos 0,hpos 1,hpos 2]
  have htinj : Function.Injective T := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [T] at h ⊢
    all_goals first
      | have H := hinj h; omega
      | linarith [hpos 0,hpos 1,hpos 2]
  have Hrel (i : Fin 4) : P i=(T i:ℂ)^3*Q i := by
    fin_cases i
    · exact hrel 0
    · exact hrel 1
    · exact hrel 2
    · simp [P,Q]
  have H0 (r : Fin 3) :
      (∑ i,mixedX 4 r i*(mixedY r 0*P i+mixedY r 1*V i))=0 := by
    have h := hp0 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,P,V] using h
  have H1 (r : Fin 3) :
      (∑ i,(T i:ℂ)*mixedX 4 r i*(mixedY r 0*P i+mixedY r 1*V i))=0 := by
    have h := hp1 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,T,P,V] using h
  have H2 (r : Fin 3) :
      (∑ i,mixedX 4 r i*(mixedY r 0*Q i+mixedY r 1*W i))=0 := by
    have h := hq0 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,Q,W] using h
  have H3 (r : Fin 3) :
      (∑ i,(T i:ℂ)^2* mixedX 4 r i*(mixedY r 0*Q i+mixedY r 1*W i))=0 := by
    have h := hq1 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,T,Q,W] using h
  obtain ⟨HP,HQ,HV,HW⟩ := four_detector T ht htinj P Q V W Hrel H0 H1 H2 H3
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    fin_cases i
    · exact congrFun HP 0
    · exact congrFun HP 1
    · exact congrFun HP 2
  · funext i
    fin_cases i
    · exact congrFun HQ 0
    · exact congrFun HQ 1
    · exact congrFun HQ 2
  · funext i
    fin_cases i
    · exact congrFun HV 0
    · exact congrFun HV 1
    · exact congrFun HV 2
  · funext i
    fin_cases i
    · exact congrFun HW 0
    · exact congrFun HW 1
    · exact congrFun HW 2

#print axioms four_detector
#print axioms three_detector

end ResearchVerification.Friedland.OddBorderSmallMixed
