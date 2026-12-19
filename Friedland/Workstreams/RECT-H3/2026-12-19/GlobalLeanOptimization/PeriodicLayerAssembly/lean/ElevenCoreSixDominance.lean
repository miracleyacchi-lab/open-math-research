import ElevenActualCoreGraphJet
import ElevenLiteralRadialJet
import PaperArcNormalize87
import Mathlib.Analysis.Complex.Basic

namespace RectangularH3.ElevenCore
open Matrix Polynomial RectangularH3.Projective
noncomputable section

variable {A B C D R J : Type*}

/-- Genuine six recorded graph charts: one rank-one radial matrix, one
surjective quotient with independent radials, six marked row inclusions. -/
def SixActualGraphs [Fintype A] [Fintype B] [Fintype D] [Fintype R] [Fintype J]
    [DecidableEq D] [DecidableEq R] [DecidableEq J] (mark : Fin 6 → Matrix (A × B) D ℂ)
    (upper : Fin 6 → Matrix D J ℂ) (lower : Fin 6 → Matrix C J ℂ) :
    Set (Fin 6 × C × D → ℂ) :=
  {z | ∃ (X₀ : A → R → ℂ) (Y₀ : B → R → ℂ) (Q : Matrix J (A × B) ℂ)
      (L : Matrix R (A × B) ℂ) (U : Matrix (A × B) J ℂ),
      let P : Matrix (A × B) R ℂ := fun i r => X₀ i.1 r * Y₀ i.2 r
      L*P=1 ∧ Q*P=0 ∧ Q*U=1 ∧
      ∀ i, (upper i*Q*mark i).det≠0 ∧ ∀ p q,
        ((lower i*Q*mark i)*(upper i*Q*mark i)⁻¹) p q=z (i,p,q)}

theorem six_actual_graph_dominance
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype R] [Fintype J]
    [DecidableEq D] [DecidableEq R] [DecidableEq J]
    (X₀ : A → R → ℂ) (Y₀ : B → R → ℂ) (Q : Matrix J (A × B) ℂ)
    (L : Matrix R (A × B) ℂ) (U : Matrix (A × B) J ℂ)
    (mark : Fin 6 → Matrix (A × B) D ℂ)
    (upper : Fin 6 → Matrix D J ℂ) (lower : Fin 6 → Matrix C J ℂ)
    (hL : L*(Matrix.of (fun (i : A × B) r => X₀ i.1 r*Y₀ i.2 r))=1)
    (hQ : Q*(Matrix.of (fun (i : A × B) r => X₀ i.1 r*Y₀ i.2 r))=0)
    (hU : Q*U=1)
    (hu : ∀ i, upper i*Q*mark i=1) (hl : ∀ i, lower i*Q*mark i=0)
    (hDirections : ∀ v : Fin 6 × C × D → ℂ,
      ∃ (X₁ : A → R → ℂ) (Y₁ : B → R → ℂ) (S : Matrix J (A × B) ℂ),
        let P := coreRadialLine X₀ X₁ Y₀ Y₁
        S*atParam P 0+Q*pCoeff 1 P=0 ∧
        ∀ i p q, (lower i*S*mark i) p q=v (i,p,q))
    (p : MvPolynomial (Fin 6 × C × D) ℂ) (hp : p≠0) :
    ∃ z ∈ SixActualGraphs (R:=R) mark upper lower, MvPolynomial.eval z p≠0 := by
  classical
  apply RectangularH3.PaperDominance57.separates
    (b := 0) (p := p) (hp := hp)
  apply RectangularH3.Paper.regular_arcs_directions87
  intro v
  obtain ⟨X₁,Y₁,S,hS,hv⟩ := hDirections v
  let P := coreRadialLine X₀ X₁ Y₀ Y₁
  have hP (t : ℂ) : atParam P t =
      fun i r => (X₀ i.1 r+t*X₁ i.1 r)*(Y₀ i.2 r+t*Y₁ i.2 r) := by
    ext i r
    exact (core_radial_line_exact X₀ X₁ Y₀ Y₁).1 t i r
  have hP0 : atParam P 0 = fun i r => X₀ i.1 r*Y₀ i.2 r := by
    rw [hP]
    ext i r
    simp
  obtain ⟨N,d,hd,hNP,hN0,hN1⟩ := actual_core_quotient_arc P L Q S
    (hP0.symm ▸ hL) (hP0.symm ▸ hQ) hS
  let g (i : Fin 6) := ((upper i).map Polynomial.C * N * (mark i).map Polynomial.C).det
  let W (i : Fin 6) := ((lower i).map Polynomial.C * N * (mark i).map Polynomial.C) *
    ((upper i).map Polynomial.C * N * (mark i).map Polynomial.C).adjugate
  have hj (i : Fin 6) : (g i).eval 0=1 ∧ atParam (W i) 0=0 ∧
      pCoeff 1 (W i)=lower i*S*mark i ∧
      ∀ t, (g i).eval t≠0 → ((g i).eval t)⁻¹ • atParam (W i) t =
        (lower i*atParam N t*mark i)*(upper i*atParam N t*mark i)⁻¹ :=
    actual_core_graph_jet N Q S d hN0 hN1 (mark i) (upper i) (lower i) (hu i) (hl i)
  let A₀ := L.map Polynomial.C * P
  let A₁ := N * U.map Polynomial.C
  let D₀ := A₀.det*A₁.det
  let Δ := D₀ * ∏ i : Fin 6, g i
  let e (i : Fin 6) := D₀ * ∏ j ∈ Finset.univ.erase i, g j
  have hA₀ (t : ℂ) : atParam A₀ t=L*atParam P t := by simp [A₀,atParam_mul,atParam_const]
  have hA₁ (t : ℂ) : atParam A₁ t=atParam N t*U := by simp [A₁,atParam_mul,atParam_const]
  have hLP0 : L*atParam P 0=1 := by rw [hP0]; exact hL
  have hd0 : D₀.eval 0=1 := by simp [D₀,eval_det,hA₀,hA₁,hLP0,hN0,hU]
  have he (i : Fin 6) : e i*g i=Δ := by
    dsimp only [e,Δ]
    rw [mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he0 (i : Fin 6) : (e i).eval 0=1 := by
    simp [e,eval_prod,hd0,fun i => (hj i).1]
  have hΔ0 : Δ.eval 0=1 := by
    simp [Δ,eval_prod,hd0,fun i => (hj i).1]
  let n : Fin 6 × C × D → ℂ[X] := fun i => e i.1 * W i.1 i.2.1 i.2.2
  refine ⟨n,Δ,by simp [hΔ0],?_,?_,?_⟩
  · intro i
    have hi := congrFun (congrFun (hj i.1).2.1 i.2.1) i.2.2
    change (W i.1 i.2.1 i.2.2).eval 0=0 at hi
    simp [n,hi]
  · intro i
    have hi := congrFun (congrFun (hj i.1).2.1 i.2.1) i.2.2
    change (W i.1 i.2.1 i.2.2).eval 0=0 at hi
    have hv' := congrFun (congrFun (hj i.1).2.2.1 i.2.1) i.2.2
    change (W i.1 i.2.1 i.2.2).coeff 1= _ at hv'
    have hDer : (W i.1 i.2.1 i.2.2).derivative.eval 0 =
        (W i.1 i.2.1 i.2.2).coeff 1 := by
      rw [←coeff_zero_eq_eval_zero]
      simp [Polynomial.coeff_derivative]
    simp [n,hΔ0,derivative_mul,hi,he0,hDer,hv',hv]
  · intro t ht
    have hData : (A₀.det.eval t≠0 ∧ A₁.det.eval t≠0) ∧
        (∀ i : Fin 6, (g i).eval t≠0) := by
      simp only [Δ,D₀,eval_mul,eval_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
        Finset.mem_univ,forall_true_left] at ht
      exact ht
    have hL' : IsUnit (L*atParam P t).det := by
      apply isUnit_iff_ne_zero.mpr
      simpa [eval_det,hA₀] using hData.1.1
    have hU' : IsUnit (atParam N t*U).det := by
      apply isUnit_iff_ne_zero.mpr
      simpa [eval_det,hA₁] using hData.1.2
    have hNP' : atParam N t*atParam P t=0 := by
      rw [←atParam_mul,hNP]
      simp [atParam]
    refine ⟨fun i r => X₀ i r+t*X₁ i r,fun i r => Y₀ i r+t*Y₁ i r,
      atParam N t,(L*atParam P t)⁻¹*L,U*(atParam N t*U)⁻¹,?_,?_,?_,?_⟩
    · rw [←hP,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hL']
    · rwa [←hP]
    · rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hU']
    · intro i
      refine ⟨?_,?_⟩
      · have hi := hData.2 i
        change (((upper i).map Polynomial.C * N * (mark i).map Polynomial.C).det).eval t≠0 at hi
        rwa [eval_det,atParam_mul,atParam_mul,atParam_const,atParam_const] at hi
      · intro a b
        rw [←(hj i).2.2.2 t (hData.2 i)]
        have hi := congrArg (Polynomial.eval t) (he i)
        rw [eval_mul] at hi
        change ((g i).eval t)⁻¹ * (W i a b).eval t = (n (i,a,b)).eval t / Δ.eval t + 0
        rw [add_zero,show n (i,a,b)=e i*W i a b from rfl,eval_mul,←hi]
        have heval : (e i).eval t≠0 := by
          intro h0
          exact ht (by rw [←hi,h0,zero_mul])
        field_simp

#print axioms six_actual_graph_dominance
end
end RectangularH3.ElevenCore
