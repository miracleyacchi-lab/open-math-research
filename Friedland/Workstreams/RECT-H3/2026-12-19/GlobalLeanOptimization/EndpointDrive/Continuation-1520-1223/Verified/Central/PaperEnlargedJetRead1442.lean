import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import SharedSpineFixedPivotPrescribedJet

namespace RectangularH3.PaperPencil
open Matrix Polynomial Module
open RectangularH3.SharedSpine

/-- Actual polynomial basis of moving Z; the same polynomial
column f of moving P₀ belongs to Z at infinitely many regular
parameters. One actual Z pivot clears its coordinate section.
The first coefficient is therefore compatible modulo Z(0).
This does not replace moving Z by an independently chosen plane. -/
theorem paper_poly_span_jet_compatible1442
    {E J : Type} [Fintype E] [Fintype J] [DecidableEq J]
    (A : Matrix E J ℂ[X]) (f : E→ℂ[X]) (pivot : J↪E)
    (hPivot : ((A.map (Polynomial.evalRingHom 0)).submatrix pivot id).det≠0)
    (T : Set ℂ) (hT : T.Infinite)
    (hContain : ∀t∈T, ∃ v : J→ℂ,
      (A.map (Polynomial.evalRingHom t))*ᵥv=(fun i=>(f i).eval t))
    (c : J→ℂ) (hc : (A.map (Polynomial.evalRingHom 0))*ᵥc=fun i=>(f i).eval 0) :
    ∃ w : J→ℂ, (A.map (Polynomial.evalRingHom 0))*ᵥw =
      (fun i=>(f i).coeff 1) - (A.map (fun q=>q.coeff 1))*ᵥc := by
  classical
  let C := A.submatrix pivot id
  let d := C.det
  let u := C.adjugate *ᵥ (fun j=>f (pivot j))
  have hClear : A*ᵥu=d • f := by
    funext i
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hT.mono
    intro t ht
    obtain ⟨v,hv⟩ := hContain t ht
    let At := A.map (Polynomial.evalRingHom t)
    let ct := At.submatrix pivot id
    have hc' : ct*ᵥv=fun j=>(f (pivot j)).eval t := by
      funext j
      exact congrFun hv (pivot j)
    have hd : d.eval t=ct.det := (Polynomial.evalRingHom t).map_det C
    have hu : (fun j=>(u j).eval t)=ct.det • v := by
      change (fun j=>Polynomial.evalRingHom t (u j))=_
      rw [show (fun j=>Polynomial.evalRingHom t (u j)) =
        (C.adjugate.map (Polynomial.evalRingHom t))*ᵥ(fun j=>(f (pivot j)).eval t) from
        funext (RingHom.map_mulVec (Polynomial.evalRingHom t) _ _)]
      have he := (Polynomial.evalRingHom t).map_adjugate C
      change C.adjugate.map (Polynomial.evalRingHom t) = (C.map (Polynomial.evalRingHom t)).adjugate at he
      rw [he]
      change ct.adjugate*ᵥ _=_
      rw [←hc',mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    change ((A*ᵥu) i-(d • f) i).eval t=0
    rw [Polynomial.eval_sub,sub_eq_zero]
    have he : (fun i=> (A*ᵥu) i |> Polynomial.eval t)=At*ᵥ(fun j=>(u j).eval t) :=
      funext (RingHom.map_mulVec (Polynomial.evalRingHom t) A u)
    rw [congrFun he i,hu,Matrix.mulVec_smul,hv]
    simp [Pi.smul_apply,smul_eq_mul,Polynomial.eval_mul,hd]
  let A₀ := A.map (Polynomial.evalRingHom 0)
  let A₁ := A.map (fun q=>q.coeff 1)
  let u₀ := fun j=>(u j).eval 0
  let u₁ := fun j=>(u j).coeff 1
  let f₀ := fun i=>(f i).eval 0
  let f₁ := fun i=>(f i).coeff 1
  let d₀ := d.eval 0
  let d₁ := d.coeff 1
  have hd₀ : d₀≠0 := by
    change d.eval 0≠0
    change (Polynomial.evalRingHom 0) C.det≠0
    rw [(Polynomial.evalRingHom 0).map_det C]
    exact hPivot
  have hInj : Function.Injective A₀.mulVec := by
    intro v w h
    apply Matrix.mulVec_injective_of_det_ne_zero hPivot
    funext j
    exact congrFun h (pivot j)
  have h0 : A₀*ᵥu₀=d₀ • f₀ := by
    funext i
    have h := congrArg (fun p : ℂ[X]=>p.eval 0) (congrFun hClear i)
    have he := RingHom.map_mulVec (Polynomial.evalRingHom 0) A u i
    change (A₀*ᵥu₀) i=d.eval 0*(f i).eval 0
    change ((A*ᵥu) i).eval 0 = (A₀*ᵥu₀) i at he
    rw [←he]
    simpa only [Pi.smul_apply,smul_eq_mul,Polynomial.eval_mul] using h
  have hU : u₀=d₀ • c := by
    apply hInj
    rw [h0,Matrix.mulVec_smul,hc]
  have h1 : A₀*ᵥu₁+A₁*ᵥu₀=d₀ • f₁+d₁ • f₀ := by
    have h := coeff_one_mv_original A u
    rw [hClear] at h
    funext i
    have he := congrFun h i
    change (A₀*ᵥu₁) i+(A₁*ᵥu₀) i=d₀*(f i).coeff 1+d₁*(f i).eval 0
    change ((d • f) i).coeff 1=(A₀*ᵥu₁) i+(A₁*ᵥu₀) i at he
    rw [←he]
    change (d*f i).coeff 1=d.eval 0*(f i).coeff 1+d.coeff 1*(f i).eval 0
    rw [Polynomial.coeff_mul, ←Polynomial.coeff_zero_eq_eval_zero,
      ←Polynomial.coeff_zero_eq_eval_zero]
    change (∑ x∈Finset.antidiagonal (0+1),d.coeff x.1*(f i).coeff x.2)=_
    rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  have h1' : A₀*ᵥu₁+d₀ • (A₁*ᵥc)=d₀ • f₁+d₁ • (A₀*ᵥc) := by
    rw [hU,Matrix.mulVec_smul] at h1
    rw [hc]
    exact h1
  refine ⟨d₀⁻¹ • (u₁-d₁ • c),?_⟩
  change A₀*ᵥ(d₀⁻¹ • (u₁-d₁ • c))=f₁-A₁*ᵥc
  rw [Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_smul]
  have hEq : A₀*ᵥu₁-d₁ • (A₀*ᵥc)=d₀ • (f₁-A₁*ᵥc) := by
    rw [smul_sub]
    calc
      _ = (A₀*ᵥu₁+d₀ • (A₁*ᵥc))-(d₁ • (A₀*ᵥc)+d₀ • (A₁*ᵥc)) := by abel
      _ = _ := by rw [h1']; abel
  rw [hEq,smul_smul,inv_mul_cancel₀ hd₀,one_smul]

#print axioms paper_poly_span_jet_compatible1442
end RectangularH3.PaperPencil
