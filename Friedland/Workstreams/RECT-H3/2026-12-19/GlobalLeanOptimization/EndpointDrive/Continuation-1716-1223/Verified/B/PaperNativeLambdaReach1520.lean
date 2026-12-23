import PaperNativeLambdaBase1550
import PaperGammaSupportCurve1520
import PaperNativeLambdaJets1550
import PaperLambdaJetDensity1520
import SharedSpineSchubertIncidenceLight1159

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Polynomial MvPolynomial RectangularH3.SharedSpine
noncomputable section

variable {E I O H Z D : Type}
variable [Fintype E] [Fintype I] [Fintype O] [Fintype H] [DecidableEq H]
  [Fintype Z] [Fintype D]

/-- Actual lambda dominance at a **fixed raw record**, not a
conditional assumption of joint lambda reachability.  The original
Gamma support motion supplies the first jet of each row replacement
coordinate; the same polynomial support curve produces all D0
hyperplane forms together on one infinite regular set. -/
theorem paper_native_lambda_reach1520
    (K : I→Submodule ℂ (E→ℂ)) (Γ : Matrix O I ℂ) (F : ∀i,K i)
    (P : Submodule ℂ (E→ℂ))
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀i,K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (g : ℕ) (hG : ∀i,finrank ℂ ((K i)⊓P : Submodule ℂ (E→ℂ))=g)
    (hE : Fintype.card E=Fintype.card H+Fintype.card Z)
    (hp : finrank ℂ P=Fintype.card H)
    (hD : Fintype.card D≤
      (finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ))+Fintype.card O*finrank ℂ P)-
        Fintype.card I*g)
    (Q : MvPolynomial (D×(H→E)) ℂ) (hQ : Q≠0) :
    ∃ (lam : D→(H→E)→ℂ) (Γ' : Matrix O I ℂ) (F' : ∀i,K i)
      (V : Matrix E H ℂ),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) ∧
      paperGammaMap1405 K Γ' F'=0 ∧ V.rank=Fintype.card H ∧
      LinearMap.range V.mulVecLin=LinearMap.range (paperSupport1405 K F') ∧
      (∀d,∑s,lam d s*(V.submatrix s _root_.id).det=0) ∧
      eval (fun q=>lam q.1 q.2) Q≠0 := by
  classical
  obtain ⟨C,row,A₀,alpha,hA0,hPivot,hsurj⟩ := paper_native_lambda_base1550 (D:=D) K Γ F P
    hspan hF hMax hSupportMax g hG hE hp hD
  let N := paperNormalRead1520 K Γ F P C row
  let lam0 := paperLambdaBase1550 A₀ row alpha
  let R : Set (D×(H→E)→ℂ) := {l | ∃ (Γ' : Matrix O I ℂ) (F' : ∀i,K i)
      (V : Matrix E H ℂ),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) ∧
      paperGammaMap1405 K Γ' F'=0 ∧ V.rank=Fintype.card H ∧
      LinearMap.range V.mulVecLin=LinearMap.range (paperSupport1405 K F') ∧
      ∀d,∑s,l (d,s)*(V.submatrix s _root_.id).det=0}
  have hJet (v : D×(H→E)→ℂ) : ∃ l : D×(H→E)→ℂ[X], ∃ T : Set ℂ,
      T.Infinite ∧ (∀ds,(l ds).eval 0=lam0 ds.1 ds.2) ∧
      (∀ds,(l ds).coeff 1=v ds) ∧ ∀t∈T,(fun ds=>(l ds).eval t)∈R := by
    let M0 (s : H→E) := (A₀.submatrix s _root_.id).det
    let w (d : D) := -(∑s,v (d,s)*M0 s)
    obtain ⟨x,hx⟩ := hsurj w
    obtain ⟨V,T,hT,hV0,hV1,hOrig⟩ := paper_gamma_support_curve1520 K Γ F P hspan hF
      hMax hSupportMax C row hPivot hp x.val x.property
    have hA' : V.map (Polynomial.evalRingHom 0)=A₀ := by
      rw [←hA0]
      ext z j
      exact hV0 z j
    have hVnorm : A₀.submatrix row _root_.id=1 := by
      rw [←hA0]
      exact hPivot
    have hn (d : D) : (V (alpha d).1 (alpha d).2).coeff 1-
          (A₀*(V.map (fun q=>q.coeff 1)).submatrix row _root_.id) (alpha d).1 (alpha d).2=
        N x (alpha d) := by
      rw [show (alpha d)=((alpha d).1,(alpha d).2) from rfl]
      simp only [N,paperNormalRead_apply1520,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.map_apply,id_eq,
        hV1,←hA0,Matrix.of_apply]
    have hx' (d : D) : (V (alpha d).1 (alpha d).2).coeff 1-
          (A₀*(V.map (fun q=>q.coeff 1)).submatrix row _root_.id) (alpha d).1 (alpha d).2 =
        -(∑s,v (d,s)*(A₀.submatrix s _root_.id).det) := (hn d).trans (hx d)
    obtain ⟨ls,hls,hls0,hls1⟩ := paper_native_lambda_jets1550 V A₀ row alpha hA' hVnorm v hx'
    refine ⟨fun ds=>ls ds.1 ds.2,T,hT,?_,?_,?_⟩
    · intro ds
      exact hls0 _ _
    · intro ds
      exact hls1 _ _
    · intro t ht
      obtain ⟨Γ',F',hmax,hF',hr,hspan'⟩ := hOrig t ht
      refine ⟨Γ',F',V.map (Polynomial.evalRingHom t),hmax,hF',hr,hspan',?_⟩
      intro d
      have he := congrArg (fun p : ℂ[X]=>p.eval t) (hls d)
      have hm (s : H→E) : (paperPlucker1520 V s).eval t=
          ((V.map (Polynomial.evalRingHom t)).submatrix s _root_.id).det :=
        (Polynomial.evalRingHom t).map_det (V.submatrix s _root_.id)
      simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_zero] at he
      change ∑ s,(ls d s).eval t*((V.map (Polynomial.evalRingHom t)).submatrix s _root_.id).det=0
      simpa only [hm] using he
  obtain ⟨lam,hR,hNZ⟩ := paper_lambda_curve_reach1520 R (fun ds=>lam0 ds.1 ds.2) hJet Q hQ
  obtain ⟨Γ',F',V,hmax,hF',hr,hspan',hLam⟩ := hR
  exact ⟨fun d s=>lam (d,s),Γ',F',V,hmax,hF',hr,hspan',hLam,hNZ⟩

#print axioms paper_native_lambda_reach1520
end
end RectangularH3.PaperPencil
